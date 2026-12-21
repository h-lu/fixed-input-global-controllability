module

public import FixedInput.Budget
public import Bridge.Forcing

/-! Detection by one extra plane of frequency κ. All ordinary coordinates
are rounded at the same time, including the auxiliary integer witnesses. -/
@[expose] public section
noncomputable section
open GC GC.Test Real Finset
namespace FixedInput

abbrev Axis (d : ℕ) := Option (Fin (d+1))
abbrev Pos (d : ℕ) := Axis d → ℝ
abbrev Planes (d : ℕ) := Axis d → ℝ × ℝ
variable {d l : ℕ}

def main (x : Pos d) : Point d := fun i => x (some i)

def radius (x : Pos d) := √(1 + ∑ i, (x i)^2)

theorem radius_sq (x : Pos d) : radius x ^ 2 = 1 + ∑ i, (x i)^2 := by
  exact sq_sqrt (by positivity)

theorem radius_one (x : Pos d) : 1 ≤ radius x :=
  one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))

theorem le_radius (x : Pos d) (i : Axis d) : |x i| ≤ radius x := by
  apply abs_le_of_sq_le_sq _ (by linarith [radius_one x])
  rw [radius_sq]
  exact (single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem R_le_radius (x : Pos d) : R (main x) ≤ radius x := by
  unfold R size main radius
  rw [Fintype.sum_option]
  apply Real.sqrt_le_sqrt
  linarith [sq_nonneg (x none)]

def freq (p : ℝ) : Axis d → ℝ
  | none => p
  | some _ => 1

theorem freq_bound {p : ℝ} (hp : 1 ≤ p) (i : Axis d) : 1 ≤ freq p i ∧ freq p i ≤ p := by
  cases i <;> simp [freq,hp]

def mismatch (T : Table d l) (x : Pos d) :=
  main x T.index * x none - main x 0 ^ 2

def penalty (T : Table d l) (x : Pos d) (y : ℝ) :=
  (W (main x 0) - y^2)^2 + (∑ j, form T.A j (main x) (main x) ^ 2) + mismatch T x ^ 2

def error (T : Table d l) (p : ℝ) (x : Pos d) (y : ℝ) :=
  penalty T x y + ∑ i, chord (freq p i * x i)

theorem penalty_nn (T : Table d l) (x : Pos d) (y : ℝ) : 0 ≤ penalty T x y := by
  unfold penalty
  positivity

theorem error_nn (T : Table d l) (p : ℝ) (x : Pos d) (y : ℝ) : 0 ≤ error T p x y :=
  add_nonneg (penalty_nn ..) (sum_nonneg fun _ _ => chord_nn _)

theorem error_estimates {T : Table d l} {p y δ : ℝ} {x : Pos d}
    (hδ : 0 ≤ δ) (h : error T p x y ≤ δ^2) :
    |W (main x 0) - y^2| ≤ δ ∧ (∀ j, |form T.A j (main x) (main x)| ≤ δ) ∧
    |mismatch T x| ≤ δ ∧
    ∀ i, |freq p i*x i - period (nearest (freq p i*x i))| ≤ 2*δ := by
  have hs : 0 ≤ ∑ i, chord (freq p i * x i) := sum_nonneg fun _ _ => chord_nn _
  have hh : penalty T x y ≤ δ^2 := (le_add_of_nonneg_right hs).trans h
  have hn : 0 ≤ ∑ j, form T.A j (main x) (main x) ^ 2 := by positivity
  unfold penalty at hh
  refine ⟨abs_le_of_sq_le_sq ?_ hδ,fun j => abs_le_of_sq_le_sq ?_ hδ,
    abs_le_of_sq_le_sq ?_ hδ,fun i => ?_⟩
  · linarith [sq_nonneg (mismatch T x)]
  · have hj := single_le_sum (f := fun j => form T.A j (main x) (main x) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ j)
    linarith [sq_nonneg (mismatch T x),sq_nonneg (W (main x 0)-y^2)]
  · linarith [sq_nonneg (W (main x 0)-y^2)]
  · have hi := single_le_sum (f := fun j => chord (freq p j * x j))
      (fun _ _ => chord_nn _) (mem_univ i)
    unfold error at h
    have hc := penalty_nn T x y
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2*δ)).mp
    linarith [angle (freq p i*x i)]

theorem unit_coord {x y δ : ℝ} {k : ℤ} (hd : δ ≤ 1/4)
    (h : |W x - y^2| ≤ δ) (hk : |x - period k| ≤ 2*δ) : k = 1 := by
  have hw := (abs_le.mp h).1
  unfold W at hw
  have hx : 5 < x ∧ x < 8 := by
    constructor
    · by_contra! hh
      nlinarith [sq_nonneg y]
    · by_contra! hh
      nlinarith [sq_nonneg y]
  have hl := abs_le.mp hk
  unfold period at hl
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1|h1
  · have h0 : (k : ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
    linarith [mul_nonpos_of_nonpos_of_nonneg h0 (by positivity : 0 ≤ 2*π)]
  · have h2 : 2 ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
    nlinarith [pi_gt_three]

theorem product_error {a b c d R p δ : ℝ} (hp : 1 ≤ p) (hR : 1 ≤ R)
    (hδ : δ ≤ 1/4) (ha : |a| ≤ R) (hb : |b| ≤ R)
    (hc : |a-c| ≤ 2*δ) (hd : |p*b-d| ≤ 2*δ) :
    |c*d - p*(a*b)| ≤ 6*p*R*δ := by
  have h0 : 0 ≤ δ := by linarith [abs_nonneg (a-c)]
  have hp' : 0 ≤ p := by linarith
  have hR' : 0 ≤ R := by linarith
  have hc' : |c| ≤ 2*R := by linarith [abs_sub_abs_le_abs_sub c a,abs_sub_comm a c]
  have hd' : |d-p*b| ≤ 2*δ := by rwa [abs_sub_comm]
  have hc'' : |c-a| ≤ 2*δ := by rwa [abs_sub_comm]
  calc
    _ = |c*(d-p*b) + (c-a)*p*b| := by ring_nf
    _ ≤ |c*(d-p*b)| + |(c-a)*p*b| := abs_add_le _ _
    _ ≤ (2*R)*(2*δ) + (2*δ)*p*R := by
      simp only [abs_mul,abs_of_nonneg hp']
      gcongr
    _ ≤ _ := by linarith [mul_nonneg (sub_nonneg.mpr hp) (mul_nonneg hR' h0)]

end FixedInput
