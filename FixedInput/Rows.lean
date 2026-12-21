module

public import FixedInput.Steering
public import Bridge.Polynomial

/-! Coordinate charts for products of scalar variables. All changes
of ordering below act by explicit projections and permutations.
Degree bounds are in the inductive integer polynomial syntax of gc13. -/
@[expose] public section
noncomputable section
open GC
namespace FixedInput

class Chart (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  Key : Type
  finite : Fintype Key
  flat : E ≃ₗ[ℝ] (Key → ℝ)

attribute [instance_reducible, instance] Chart.finite
export Chart (Key flat)

instance realChart : Chart ℝ where
  Key := Unit
  finite := inferInstance
  flat :=
    { toFun := fun r _ => r
      invFun := fun x => x ()
      left_inv := fun _ => rfl
      right_inv := fun x => by ext ⟨⟩; rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

instance complexChart : Chart ℂ where
  Key := Bool
  finite := inferInstance
  flat :=
    { toFun := fun z i => if i then z.re else z.im
      invFun := fun x => ⟨x true,x false⟩
      left_inv := fun _ => rfl
      right_inv := fun x => by funext i; cases i <;> rfl
      map_add' := by intros; funext i; cases i <;> rfl
      map_smul' := by intros; funext i; cases i <;> simp }

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Chart E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Chart F] {I : Type} [Fintype I]

instance pairChart : Chart (E × F) where
  Key := Key E ⊕ Key F
  finite := inferInstance
  flat :=
    { toFun := fun z => Sum.elim (flat z.1) (flat z.2)
      invFun := fun x => (flat.symm (x ∘ Sum.inl),flat.symm (x ∘ Sum.inr))
      left_inv := by intro z; simp [Function.comp_def]
      right_inv := by
        intro x
        simp only [LinearEquiv.apply_symm_apply]
        funext i
        cases i <;> rfl
      map_add' := by intros; funext i; cases i <;> simp
      map_smul' := by intros; funext i; cases i <;> simp }

instance piChart : Chart (I → E) where
  Key := I × Key E
  finite := inferInstance
  flat :=
    { toFun := fun z i => flat (z i.1) i.2
      invFun := fun x i => flat.symm (fun j => x (i,j))
      left_inv := by intro z; funext i; simp
      right_inv := by intro x; funext i; simp
      map_add' := by intros; funext i; simp
      map_smul' := by intros; funext i; simp }

abbrev dim (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Chart E] :=
  Fintype.card (Key E)

def number (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Chart E]
    [FiniteDimensional ℝ E] : E ≃L[ℝ] Vec (dim E) :=
  (flat.trans (LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin (Key E)).symm)).toContinuousLinearEquiv

theorem number_flat [FiniteDimensional ℝ E] (x : E) (i : Key E) :
    number E x (Fintype.equivFin (Key E) i) = flat x i := by
  change flat x ((Fintype.equivFin (Key E)).symm _) = _
  rw [Equiv.symm_apply_apply]

variable {n k : ℕ}

def Rows (k : ℕ) (x : Vec n → E) : Prop :=
  ∀ i : Key E, ZPoly n k (fun t => flat (x t) i)

namespace Rows

theorem fst {z : Vec n → E × F} (hz : Rows k z) : Rows k (fun t => (z t).1) :=
  fun i => hz (Sum.inl i : Key E ⊕ Key F)

theorem snd {z : Vec n → E × F} (hz : Rows k z) : Rows k (fun t => (z t).2) :=
  fun i => hz (Sum.inr i : Key E ⊕ Key F)

theorem pair {z : Vec n → E × F} (hx : Rows k (fun t => (z t).1))
    (hy : Rows k (fun t => (z t).2)) : Rows k z := by
  intro i
  change Key E ⊕ Key F at i
  cases i with
  | inl i => exact hx i
  | inr i => exact hy i

theorem atIndex {z : Vec n → I → E} (hz : Rows k z) (i : I) :
    Rows k (fun t => z t i) := fun j => hz (i,j)

theorem make {z : Vec n → I → E} (hz : ∀ i, Rows k (fun t => z t i)) :
    Rows k z := by
  intro i
  change I × Key E at i
  exact hz i.1 i.2

theorem scalar {x : Vec n → ℝ} (hx : Rows k x) : ZPoly n k x := hx ()

theorem real {x : Vec n → ℝ} (hx : ZPoly n k x) : Rows k x := fun _ => hx

theorem re {z : Vec n → ℂ} (hz : Rows k z) : ZPoly n k (fun t => (z t).re) := hz true

theorem im {z : Vec n → ℂ} (hz : Rows k z) : ZPoly n k (fun t => (z t).im) := hz false

theorem complex {z : Vec n → ℂ} (hr : ZPoly n k (fun t => (z t).re))
    (hi : ZPoly n k (fun t => (z t).im)) : Rows k z := by
  intro i
  change Bool at i
  cases i
  · exact hi
  · exact hr

theorem unnumber [FiniteDimensional ℝ E] {x : Vec n → Vec (dim E)} (hx : Rows k x) :
    Rows k (fun t => (number E).symm (x t)) := by
  intro i
  simp only [← number_flat,ContinuousLinearEquiv.apply_symm_apply]
  exact (hx.atIndex _).scalar

end Rows
end FixedInput
