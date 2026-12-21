module

public import FixedInput.Forcing

/-! Uniform forcing bound. The cutoff for recovering an integer solution
depends on the frequency and the amplitude, never on the size or number
of possible witnesses at a given prefix. -/
@[expose] public section
noncomputable section
open GC GC.Test Real
namespace FixedInput

theorem small_error {R M D b E : ℝ} (hr : 1 ≤ R) (hm : 1 ≤ M)
    (hd : 0 ≤ D) (hE : 0 ≤ E) (hcut : 8*D*M^2 ≤ R)
    (h : (b-R^2)^2 + b^2*(E/2) ≤ D*R) :
    E ≤ (1 / (M*R))^2 := by
  have hp : 0 < R := by linarith
  have hmp : 0 < M := by linarith
  have h₁ : 8*D ≤ R := le_trans (le_mul_of_one_le_right (by positivity) (by nlinarith)) hcut
  have h₂ : 8*(D*R) ≤ (R^2)^2 := by
    calc
      _ ≤ R^2 := by linarith [mul_le_mul_of_nonneg_right h₁ hp.le]
      _ ≤ _ := by nlinarith [show 1 ≤ R^2 by nlinarith]
  have h₃ : R^2 ≤ 2*b := by
    by_contra! hn
    nlinarith [mul_nonneg (sq_nonneg b) (show 0 ≤ E/2 by positivity), pow_pos hp 4]
  have h₄ : (R^2)^2 ≤ (2*b)^2 := pow_le_pow_left₀ (sq_nonneg _) h₃ 2
  have h₅ : R^4*E ≤ 8*D*R := by
    linarith [mul_le_mul_of_nonneg_right h₄ hE,sq_nonneg (b-R^2)]
  rw [div_pow,one_pow,le_div_iff₀ (by positivity : 0 < (M*R)^2)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  calc
    _ = R^4*E*M^2 := by ring
    _ ≤ 8*D*R*M^2 := mul_le_mul_of_nonneg_right h₅ (sq_nonneg _)
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hcut hp.le]

variable {d l e : ℕ} {C : ℝ} (T : Table d l)

theorem drive_bound (x : Pos d) {U : ℝ} (hu : |U| ≤ C) (p : ℝ) :
    drive T x U + p^2 ≤ (C+1+p^2)*radius x := by
  have h1 := mul_le_mul (le_radius x (some T.gain)) hu (abs_nonneg _)
    (by linarith [radius_one x])
  rw [← abs_mul] at h1
  have h2 := le_radius x (some T.cost)
  unfold drive main
  linarith [(abs_le.mp h1).2,(abs_le.mp h2).1,
    mul_le_mul_of_nonneg_left (radius_one x) (sq_nonneg p)]

theorem drive_recovered {x : Pos d} {k : Fin (d+1) → ℤ} {B U : ℝ}
    (hu : |U| ≤ C) (hh : (k T.gain : ℝ)*U - k T.cost ≤ B)
    (he : ∀ i, |main x i - period (k i)| ≤ 1) :
    drive T x U ≤ 2*π*B + C + 1 := by
  have hg := mul_le_mul (he T.gain) hu (abs_nonneg _) zero_le_one
  rw [← abs_mul] at hg
  have hx := (abs_le.mp hg).2
  have hy := (abs_le.mp (he T.cost)).1
  unfold period at hx hy
  unfold drive
  linarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*π)]

theorem force_ceiling (hc : 0 ≤ C) (h : ¬Good e C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x : Pos d) y r s a v w U, |U| ≤ C →
      exp r * force T (prime e) x y r s a v w U ≤ K*s^2 := by
  obtain ⟨B,hB⟩ := T.finite h
  let M := precision T e
  let p : ℝ := prime e
  let D := C+1+p^2
  have hM : 1 ≤ M := by unfold M; linarith [precision_ge T e]
  have hD : 0 ≤ D := by unfold D; positivity
  let cap := max 1 (max (D*(8*D*M^2)) (2*π*B+C+1+p^2))
  have hcap : 1 ≤ cap := le_max_left ..
  have hpos : 0 < cap := by linarith
  refine ⟨exp cap * cap,by positivity,?_⟩
  intro x y r s a v w U hu
  rcases le_or_gt (force T p x y r s a v w U) 0 with hF | hF
  · exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos r).le hF).trans (by positivity)
  obtain ⟨_,hr,hf⟩ := ratio_estimate (prime_ge e) hF
  have hE := error_nn T p x y
  have he : 0 ≤ (a/s)^2 * (error T p x y/2) := by positivity
  have hd : drive T x U + p^2 ≤ cap := by
    have hub : drive T x U + p^2 ≤ D*radius x := drive_bound T x hu p
    rcases le_total (radius x) (8*D*M^2) with hs | hl
    · exact hub.trans ((mul_le_mul_of_nonneg_left hs hD).trans
        ((le_max_left ..).trans (le_max_right ..)))
    have hδ := small_error (radius_one x) hM hD hE hl (b := a/s)
      (by linarith [sq_nonneg r])
    have hp : 0 < M*radius x := mul_pos (by linarith) (by linarith [radius_one x])
    have hx : precision T e * radius x * (1/(M*radius x)) ≤ 1 := by
      change M*radius x * (1/(M*radius x)) ≤ 1
      rw [mul_one_div,div_self hp.ne']
    obtain ⟨k,hk,ht⟩ := recover (by positivity) hx hδ
    have hU := drive_recovered T hu (hB k hk _ (abs_le.mp hu).2) ht
    exact (add_le_add_left hU (p^2)).trans ((le_max_right ..).trans (le_max_right ..))
  have hr' : r ≤ cap := by
    have hsq : r^2 ≤ cap := by linarith [sq_nonneg (a/s-radius x^2)]
    nlinarith
  calc
    _ ≤ exp r * (s^2 * (drive T x U + p^2)) := mul_le_mul_of_nonneg_left hf (exp_pos _).le
    _ ≤ exp r * (s^2 * cap) := by gcongr
    _ ≤ exp cap * (s^2 * cap) := by gcongr
    _ = _ := by ring

end FixedInput
