module

public import FixedInput.Selection

/-! The scalar forcing in (3.6), in real planar coordinates. -/
@[expose] public section
noncomputable section
open GC GC.Test Real Finset
namespace FixedInput
variable {d l : ℕ}

def θ (p : ℝ) (x : Pos d) (i : Axis d) : ℝ × ℝ :=
  (cos (freq p i * x i),sin (freq p i * x i) / freq p i)

def pairing (p : ℝ) (x : Pos d) (z : Planes d) :=
  ∑ i, ((z i).1 * (θ p x i).1 + (z i).2 * (θ p x i).2)

def norm2 (x : Pos d) := ∑ i, (x i)^2

def square (z : Planes d) := ∑ i, ((z i).1^2 + (z i).2^2)

def off (p : ℝ) (x : Pos d) : Planes d :=
  fun i => ((θ p x i).1 - 1, (θ p x i).2)

def horizontal (z : Planes d) := ∑ i, (z i).1

def leak (p : ℝ) (x : Pos d) (s : ℝ) (v : Planes d) :=
  s * (pairing p x v - horizontal v) - 4 * norm2 x * square v

def gap (T : Table d l) (p : ℝ) (x : Pos d) (y : ℝ) :=
  penalty T x y + ∑ i, (1 - (θ p x i).1)

def drive (T : Table d l) (x : Pos d) (U : ℝ) :=
  main x T.gain * U - main x T.cost

def force (T : Table d l) (p : ℝ) (x : Pos d) (y r s a : ℝ)
    (v : Planes d) (w U : ℝ) :=
  s^2 * (drive T x U - 1 - r^2) - (a - s*(1+norm2 x))^2 - w^2 -
    a^2 * gap T p x y + leak p x s v

theorem gap_ge (T : Table d l) (p : ℝ) (x : Pos d) (y : ℝ) :
    error T p x y ≤ 2 * gap T p x y := by
  have h (t : ℝ) : chord t = 2*(1-cos t) := by
    unfold chord
    linarith [sin_sq_add_cos_sq t]
  simp only [error,gap,h,θ,← mul_sum]
  linarith [penalty_nn T x y]

theorem off_le {p : ℝ} (hp : 1 ≤ p) (x : Pos d) : square (off p x) ≤ p^2 * norm2 x := by
  rw [square,norm2,mul_sum]
  apply sum_le_sum
  intro i _
  obtain ⟨h1,h2⟩ := freq_bound hp i
  let t := freq p i * x i
  have h : (sin t / freq p i)^2 ≤ (sin t)^2 := by
    rw [div_pow]
    exact div_le_self (sq_nonneg _) (by nlinarith)
  calc
    _ ≤ chord t := add_le_add le_rfl h
    _ ≤ t^2 := chord_bound _
    _ ≤ _ := by
      unfold t
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

theorem leak_bound {p : ℝ} (hp : 1 ≤ p) (x : Pos d) (s : ℝ) (v : Planes d) :
    leak p x s v ≤ p^2*s^2/16 := by
  let coord := fun (z : Planes d) (i : Axis d × Bool) =>
    if i.2 then (z i.1).1 else (z i.1).2
  have he (z : Planes d) : ∑ i, coord z i ^ 2 = square z := by
    rw [Fintype.sum_prod_type]
    simp [square,coord]
  have hx : ∑ i, coord v i * coord (off p x) i = pairing p x v - horizontal v := by
    rw [Fintype.sum_prod_type,pairing,horizontal,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [coord,Fintype.sum_bool,off,ite_true,Bool.false_eq_true,ite_false]
    ring
  have h := sum_mul_sq_le_sq_mul_sq univ (coord v) (coord (off p x))
  rw [he,he,hx] at h
  have hv : 0 ≤ square v := by unfold square; positivity
  have hm := mul_le_mul_of_nonneg_left (h.trans
    (mul_le_mul_of_nonneg_left (off_le hp x) hv)) (sq_nonneg s)
  let D := pairing p x v - horizontal v
  have hc : 0 ≤ (s*D - p^2*s^2/8)^2 := sq_nonneg _
  have heq : s^2*D^2 ≤ s^2*(square v*(p^2*norm2 x)) := hm
  have h0 : 0 ≤ norm2 x := by unfold norm2; positivity
  by_cases hsz : s = 0
  · rw [hsz,leak]
    nlinarith [mul_nonneg h0 hv]
  have hp' : 0 < p^2*s^2 := mul_pos (by nlinarith) (sq_pos_of_ne_zero hsz)
  change s*D - 4*norm2 x*square v ≤ _
  apply le_of_mul_le_mul_left _ hp'
  linarith

theorem ratio_estimate {T : Table d l} {p : ℝ} {x : Pos d} {y r s a w U : ℝ}
    {v : Planes d} (hp : 1 ≤ p) (hf : 0 < force T p x y r s a v w U) :
    s ≠ 0 ∧
    r^2 + (a/s - radius x^2)^2 + (a/s)^2*(error T p x y / 2) ≤ drive T x U + p^2 ∧
    force T p x y r s a v w U ≤ s^2 * (drive T x U + p^2) := by
  have he := error_nn T p x y
  have hg := gap_ge T p x y
  have hv := leak_bound hp x s v
  have ha := mul_le_mul_of_nonneg_left hg (sq_nonneg a)
  have hh : force T p x y r s a v w U +
      (s^2*r^2 + (a-s*radius x^2)^2 + a^2*(error T p x y/2)) ≤ s^2*(drive T x U + p^2) := by
    unfold force
    rw [radius_sq]
    unfold norm2 at *
    linarith [sq_nonneg w,sq_nonneg s,mul_nonneg (sq_nonneg p) (sq_nonneg s)]
  have hn : 0 ≤ s^2*r^2 + (a-s*radius x^2)^2 + a^2*(error T p x y/2) := by positivity
  have hs : s ≠ 0 := by
    intro h
    have h' : 0 < s^2*(drive T x U + p^2) := by linarith
    simp [h] at h'
  refine ⟨hs,?_,by linarith⟩
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hs)
  rw [show s^2*(r^2 + (a/s-radius x^2)^2 + (a/s)^2*(error T p x y/2)) =
      s^2*r^2+(a-s*radius x^2)^2+a^2*(error T p x y/2) by field_simp]
  linarith

end FixedInput
