module

public import FixedInput.Statement

/-! Checks made directly against the statement. These require no details
of the actuator, the arithmetic encoding or the proof of the upper bound. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Denumerable
open scoped Classical
namespace FixedInput.Paper

variable {k n z : ℕ} {f : Field n} {C : ℝ}

theorem Represents.success (h : Represents z f) : Success z ↔ GCAt f 1 := by
  obtain ⟨_,hz,_,hf⟩ := h
  rw [Success,hz,hf]

/-- The obstruction keeps a solution in S at every intermediate time. -/
theorem Trapped.forward (h : Trapped f C) :
    ∃ S : Set (State n), IsClosed S ∧ (0 : State n) ∈ interior S ∧ S ≠ univ ∧
      ∀ a b : ℝ, a ≤ b → ∀ (U : ℝ → ℝ) (x : ℝ → State n),
      (∀ᵐ t ∂volume.restrict (Icc a b), |U t| ≤ C) →
      Solution f U x a b → x a ∈ S → ∀ t ∈ Icc a b, x t ∈ S := by
  obtain ⟨S,hs,h0,hproper,hS⟩ := h
  refine ⟨S,hs,h0,hproper,?_⟩
  intro a b hab U x hu hx ha t ht
  have hi : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  exact hS a t ht.1 U x (ae_restrict_of_ae_restrict_of_subset hi hu)
    ⟨hx.1.mono (by rwa [uIcc_of_le ht.1,uIcc_of_le hab]),
      ae_restrict_of_ae_restrict_of_subset hi hx.2⟩ ha

theorem Trapped.excludes (h : Trapped f C) (hc : 0 ≤ C) : ¬GCAt f C := by
  obtain ⟨S,_,h0,hproper,hS⟩ := h
  intro hg
  apply hproper
  apply Set.eq_univ_of_forall
  intro q
  obtain ⟨ℓ,σ,d,U,x,hw,hx,hq,hs⟩ := hg 0 q
  have ht : 0 ≤ ∑ i, d i := Finset.sum_nonneg (fun i _ => (hw.2.1 i).le)
  have hb (t) : |U t| ≤ C := by
    rcases hw.2.2.1 t with he|he <;> simp [he,abs_of_nonneg hc]
  rw [← hq]
  exact hS 0 _ ht U x (.of_forall hb) hs (hx.symm ▸ interior_subset h0)

namespace Family
variable {i j r : Fin (k+1)} {g : PolynomialVector (k+1)} {code : ℕ → ℕ}
  (h : Family i j r g code)
include h

theorem at_one (e : ℕ) : GCAt (member i j r g e) 1 ↔ Tot e := by
  have h1 := Set.ext_iff.mp (h.spectrum e) 1
  by_cases ht : Tot e <;> simpa [ht,amplitudes] using h1

theorem code_iff (e : ℕ) : Success (code e) ↔ Tot e :=
  (h.represents e).success.trans (h.at_one e)

theorem at_two (e : ℕ) : GCAt (member i j r g e) 2 := by
  have h2 : (2:ℝ) ∈ amplitudes (member i j r g e) := by
    rw [h.spectrum]
    split
    · exact one_lt_two.le
    · exact one_lt_two
  exact h2.2

theorem infimum (e : ℕ) : sInf (amplitudes (member i j r g e)) = 1 := by
  rw [h.spectrum]
  split
  · exact csInf_Ici
  · exact csInf_Ioi

theorem below (e : ℕ) (hc : 0 ≤ C) (hl : C < 1) : Trapped (member i j r g e) C := by
  apply h.invariant _ _ hc
  rw [h.spectrum]
  split
  · exact not_le.mpr hl
  · exact not_lt.mpr hl.le

theorem at_one_failure {e : ℕ} (ht : ¬Tot e) : Trapped (member i j r g e) 1 := by
  apply h.invariant _ _ zero_le_one
  simp [h.spectrum,ht]

end Family

open Nat.Partrec Code

theorem index_zero : Tot 0 ∧ kappa 0 = 2 := by
  constructor
  · change Tot (Encodable.encode Code.zero)
    simp [Tot,eval]
    exact fun _ => trivial
  · exact Nat.nth_count Nat.prime_two

theorem index_eleven : ¬Tot 11 ∧ kappa 11 = 37 := by
  constructor
  · change ¬Tot (Encodable.encode (Code.rfind' Code.succ))
    intro h
    specialize h 0
    rw [ofNat_encode,eval,Nat.unpaired] at h
    simp [eval] at h
    obtain ⟨n,hn,_⟩ := Nat.rfind_dom.mp h
    simp at hn
  · have he : Nat.count Nat.Prime 37 = 11 := by decide
    rw [kappa,← he]
    exact Nat.nth_count (by decide : Nat.Prime 37)

end FixedInput.Paper
