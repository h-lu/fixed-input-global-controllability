module

public import FixedInput.Positions

/-! A symbolic dimension count for this witness of (1.3). The count
uses only the number of variables in the fixed Diophantine presentation. -/
@[expose] public section
noncomputable section
namespace FixedInput
namespace Size

def axes (d : ℕ) := d + 2
def registers (d : ℕ) := (axes d + 4)^4
def accelerations (d : ℕ) := 3 * axes d + 5 + registers d
def dimension (d : ℕ) := 3 * axes d + 4 * accelerations d + 5

theorem glyphs (d : ℕ) : Fintype.card (Glyph d) = axes d + 4 := by
  let a : Glyph d ≃ (Unit ⊕ Axis d ⊕ Unit ⊕ Unit ⊕ Unit) :=
    { toFun := fun
        | .blank => .inl ()
        | .ix i => .inr (.inl i)
        | .ordinate => .inr (.inr (.inl ()))
        | .speed => .inr (.inr (.inr (.inl ())))
        | .level => .inr (.inr (.inr (.inr ())))
      invFun := fun
        | .inl _ => .blank
        | .inr (.inl i) => .ix i
        | .inr (.inr (.inl _)) => .ordinate
        | .inr (.inr (.inr (.inl _))) => .speed
        | .inr (.inr (.inr (.inr _))) => .level
      left_inv := by intro x; cases x <;> rfl
      right_inv := by rintro (a|b|c|e|f) <;> rfl }
  rw [Fintype.card_congr a]
  simp [Axis,axes]
  omega

theorem slots (d : ℕ) : Fintype.card (Slot d) = registers d := by
  simp [Slot,glyphs,registers]

theorem dim_product (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Chart E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Chart F] :
    dim (E × F) = dim E + dim F := Fintype.card_sum

theorem dim_vector (I E : Type) [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Chart E] : dim (I → E) = Fintype.card I * dim E := Fintype.card_prod _ _

theorem dim_real : dim ℝ = 1 := Fintype.card_unit
theorem dim_complex : dim ℂ = 2 := Fintype.card_bool

theorem dim_acc (d : ℕ) : dim (Acc d) = accelerations d := by
  have h : Fintype.card (Axis d) = axes d := by simp [Axis,axes]
  simp only [Acc,Vel,Base,Pos,Aux,Planes,Register,dim_product,dim_vector,dim_real,
    h,slots,accelerations]
  ring

set_option maxRecDepth 4000
theorem bank (m : ℕ) : dim (Bank m) = (m+1) * 2 := by
  exact (dim_vector (Fin (m+1)) ℂ).trans (by rw [dim_complex,Fintype.card_fin])

theorem dim_body (d : ℕ) : dim (Body (dim (Acc d)) d) = dimension d := by
  have h : Fintype.card (Axis d) = axes d := by simp [Axis,axes]
  simp only [Body,Stack,Stage,Carriage,Head,Pilot,Frame,Jet,dim_product,bank]
  simp only [Pos,Planes,Register,dim_product,dim_vector,dim_real,
    h,slots,dimension,accelerations]
  ring

theorem dim_layout {d k : ℕ} (o : Positions.Layout (dim (Acc d)) d k) :
    k+1 = dimension d := by
  rw [← dim_body,dim,Fintype.card_congr o.perm,Fintype.card_fin]

end Size
end FixedInput
