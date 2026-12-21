module

public import FixedInput.Realization
public import FixedInput.Dimension

/-! Global solutions, exact endpoints, and the full amplitude set.
The converse uses a forward invariant set for an entire interval of inputs. -/
@[expose] public section
noncomputable section
open GC GC.Arithmetic Set
open scoped Classical
namespace FixedInput
variable {m d l k : ℕ} {T : Table d l} {e : Acc d ≃L[ℝ] Vec m}

/-- The dynamics assertions of Theorem 1.1. The obstruction also covers zero. -/
structure Dynamics (M : Model k) : Prop where
  complete : ∀ a, CompleteFlow (M.field a)
  spectrum : ∀ a, M.amplitudes a = if Total a then Ici 1 else Ioi 1
  invariant : ∀ a C, 0 ≤ C → C ∉ M.amplitudes a → Obstruction (M.field a) C

namespace Dynamics
variable {M : Model k}

theorem threshold (h : Dynamics M) (a : ℕ) : Total a ↔ Controls (M.field a) 1 := by
  have h1 := Set.ext_iff.mp (h.spectrum a) 1
  by_cases ht : Total a <;> simpa [Model.amplitudes,ht] using h1.symm

theorem two (h : Dynamics M) (a : ℕ) : Controls (M.field a) 2 := by
  have h2 : (2:ℝ) ∈ M.amplitudes a := by rw [h.spectrum]; split <;> norm_num
  exact h2.2

theorem of_criterion (hc : ∀ a, CompleteFlow (M.field a))
    (h : ∀ a C, Good a C → Controls (M.field a) C)
    (hb : ∀ a C, 0 ≤ C → ¬Good a C → Obstruction (M.field a) C) : Dynamics M := by
  refine ⟨hc,?_,fun a C hp hn => hb a C hp (fun hg => hn ⟨hg.positive,h a C hg⟩)⟩
  intro a
  ext C
  have he : C ∈ M.amplitudes a ↔ Good a C := by
    refine ⟨fun hh => ?_,fun hg => ⟨hg.positive,h a C hg⟩⟩
    by_contra hn
    exact (hb a C hh.1.le hn).excludes hh.1.le hh.2
  rw [he]
  by_cases ha : Total a
  · simp [Good,ha,le_iff_lt_or_eq,eq_comm]
  · simp [Good,ha]

end Dynamics

set_option maxRecDepth 4000

theorem dynamics (A : Expansion m T) (o : Positions.Layout m d k) (M : Model k)
    (hM : ∀ a x, M.member a x = o.transform (drift e A (prime a) (o.transform.symm x))) :
    Dynamics M := by
  have ht (a) : Tower (M.member a) := by
    rw [funext (hM a)]
    exact (drift_tower e A (prime a)).transport _
  have hd (a) : ContDiff ℝ 1 (M.member a) := by
    rw [funext (hM a)]
    exact o.transform.contDiff.comp ((drift_diff e A (prime a)).comp o.transform.symm.contDiff)
  have he (a u x) : M.field a u x =
      o.transform (physical e A (prime a) u (o.transform.symm x)) := by
    simp only [Model.field,physical,hM,map_add,map_smul,o.input]
  apply Dynamics.of_criterion (fun a => (ht a).complete (hd a).continuous (Wire.last k))
  · intro a C hg
    have hf : Regular (M.field a) := (ht a).regular (hd a) _
    have hp : Respects (physical e A (prime a)) (M.field a) o.transform := by
      apply respect_of_deriv (physical_regular e A _) hf
      intro u x t hx
      rw [he,ContinuousLinearEquiv.symm_apply_apply]
      exact o.transform.hasFDerivAt.comp_hasDerivAt t hx
    have hu : Uniformly (M.field a) C := Uniformly.map (physical_uniform e A hg) hp o.transform.continuous
      o.transform.symm o.transform.symm.continuous o.transform.apply_symm_apply
    exact Uniformly.exact hu hf (M.analytic a) hg.positive
      (additive_mixing (M.member a) (Wire.last k) hg.positive)
  · intro a C hc hn
    exact (physical_obstruction e A hc hn).transport o.transform (he a)

theorem realize_table (T : Table d l) (he : IntegralWiring e) :
    ∃ k, Nonempty (Positions.Layout m d k) ∧ ∃ M : Model k, Dynamics M := by
  obtain ⟨k,⟨o⟩⟩ := Positions.layout m d
  obtain ⟨M,hM⟩ := Positions.realize (expansion m T) o he
  exact ⟨k,⟨o⟩,M,dynamics _ o M hM⟩

theorem model_of_table (T : Table d l) :
    ∃ k, k+1 = Size.dimension d ∧ ∃ M : Model k, Dynamics M := by
  obtain ⟨k,⟨o⟩,h⟩ := realize_table T (integral_number d)
  exact ⟨k,Size.dim_layout o,h⟩

end FixedInput
