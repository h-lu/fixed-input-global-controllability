module

public import FixedInput.Wire

/-! Named locations of the varying coefficient and of the input.
These are independent of the chosen machine index. -/
@[expose] public section
noncomputable section
open GC Sum
namespace FixedInput
namespace Positions

set_option maxRecDepth 4000

def input (m d : ℕ) : Key (Body m d) :=
  inl (inl (inl (inl (inl (inl ((0 : Fin (m+1)),true))))))

def vel {d : ℕ} (m : ℕ) (i : Key (Vel d)) : Key (Body m d) :=
  inl (inl (inl (inl (inr i))))

def u (m d : ℕ) : Key (Body m d) :=
  vel (d := d) m (inl (inl ((none : Axis d),())))

def b (m d : ℕ) : Key (Body m d) := vel (d := d) m (inl (inr (inr ())))

def s (m d : ℕ) : Key (Body m d) := vel (d := d) m (inr (inl ()))

def v (m d : ℕ) : Key (Body m d) :=
  vel (d := d) m (inr (inr (inr (inl ((none : Axis d),inr ())))))

def plane {d : ℕ} (m : ℕ) (i : Axis d) (j : Unit ⊕ Unit) : Key (Body m d) :=
  inl (inl (inr (i,j)))

def horizontal (m d : ℕ) := plane (d := d) m none (inl ())
def vertical (m d : ℕ) := plane (d := d) m none (inr ())

variable {m d l k : ℕ}
theorem read_input (x : Body m d) : flat x (input m d) = (x.front.1.1 0).re := rfl
theorem read_u (x : Body m d) : flat x (u m d) = x.front.2.u none := rfl
theorem read_b (x : Body m d) : flat x (b m d) = x.front.2.b := rfl
theorem read_s (x : Body m d) : flat x (s m d) = x.front.2.s := rfl
theorem read_v (x : Body m d) : flat x (v m d) = (x.front.2.v none).2 := rfl
theorem read_h (x : Body m d) : flat x (horizontal m d) = (x.planes none).1 := rfl
theorem read_z (x : Body m d) : flat x (vertical m d) = (x.planes none).2 := rfl

theorem integral (j : Key (Body m d)) :
    flat (inputLine m d) j = 0 ∨ flat (inputLine m d) j = 1 := by
  have hz {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Chart X] (i : Key X) :
      flat (0:X) i = 0 ∨ flat (0:X) i = 1 := by simp
  rcases j with j|i
  · rcases j with j|i
    · rcases j with j|i
      · rcases j with j|i
        · rcases j with j|i
          · rcases j with j|i
            · rcases j with ⟨a,b⟩
              cases b
              · exact Or.inl Complex.one_im
              · exact Or.inr Complex.one_re
            · exact hz (X := Acc d) i
          · exact hz (X := Vel d) i
        · exact hz (X := Base d) i
      · exact hz (X := Planes d) i
    · exact hz (X := Register d) i
  · exact hz (X := ℝ) i

abbrev Layout (m d k : ℕ) := Wire.Order (inputLine m d) k

theorem layout (m d : ℕ) : ∃ k, Nonempty (Layout m d k) := by
  obtain ⟨k,o,he⟩ := Wire.order (E := Body m d) (input m d)
  refine ⟨k,⟨o,?_,integral⟩⟩
  rw [← he,Wire.order_apply,read_input]
  exact Complex.one_re

theorem apart : u m d ≠ horizontal m d ∧ u m d ≠ vertical m d ∧
    horizontal m d ≠ vertical m d := by
  refine ⟨?_,?_,?_⟩ <;> intro h <;> cases h

theorem off_u : flat (inputLine m d) (u m d) = 0 := rfl
theorem off_b : flat (inputLine m d) (b m d) = 0 := rfl
theorem off_s : flat (inputLine m d) (s m d) = 0 := rfl
theorem off_v : flat (inputLine m d) (v m d) = 0 := rfl
theorem off_h : flat (inputLine m d) (horizontal m d) = 0 := rfl
theorem off_z : flat (inputLine m d) (vertical m d) = 0 := rfl

def bump (m d : ℕ) (a : ℝ) : Body m d :=
  (((0,fun i => (0,if i = none then a else 0)),0),0)

theorem bump_value (a : ℝ) : flat (bump m d a) (vertical m d) = a := by
  rw [read_z]
  simp [bump,Body.planes]

theorem bump_other (a : ℝ) {j : Key (Body m d)} (h : j ≠ vertical m d) :
    flat (bump m d a) j = 0 := by
  have hz {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Chart X] (i : Key X) :
      flat (0:X) i = 0 := by simp
  rcases j with j|i
  · rcases j with j|i
    · rcases j with j|i
      · exact hz (X := Carriage m d) j
      · rcases i with ⟨i,j|j⟩
        · rfl
        · change (if i = none then a else 0) = 0
          split
          next he => exact (h (by subst i; rfl)).elim
          next => rfl
    · exact hz (X := Register d) i
  · exact hz (X := ℝ) i

theorem bump_flat (o : Layout m d k) (a : ℝ) :
    o.transform (bump m d a) = a • (Pi.single (o.perm (vertical m d)) 1 : Vec (k+1)) := by
  have hx : Wire.orderMap o.perm (bump m d a) (Fin.last k) = 0 := by
    obtain ⟨i,hi⟩ := o.perm.surjective (Fin.last k)
    rw [← hi,Wire.order_apply]
    exact bump_other a (fun he => (o.off off_z) (he ▸ hi))
  change Wire.remove _ o.pivot (Wire.orderMap o.perm (bump m d a)) = _
  rw [Wire.remove_apply,hx,zero_smul,sub_zero]
  funext j
  obtain ⟨i,rfl⟩ := o.perm.surjective j
  rw [Wire.order_apply,Pi.smul_apply]
  by_cases he : i = vertical m d
  · simp [he,bump_value]
  · simp [bump_other a he,Pi.single_eq_of_ne (o.perm.injective.ne he)]

variable {T : Table d l} (e : Acc d ≃L[ℝ] Vec m) (A : Expansion m T)

theorem drift_change (κ : ℝ) (x : Body m d) :
    drift e A κ x = drift e A 0 x +
      bump m d (κ^2 * flat x (u m d) * flat x (horizontal m d)) := by
  have he : turns κ x.1.1 = turns 0 x.1.1 +
      fun i => ((0:ℝ),if i = none then κ^2 * flat x (u m d) * flat x (horizontal m d)
        else 0) := by
    funext i
    cases i <;> simp [turns,planeRate,freq,read_u,read_h,Body.front,Body.planes]
    ring
  simp only [drift,stack,stage,bump,he,Prod.mk_add_mk,add_zero]

theorem row (x : Body m d) :
    flat (drift e A 0 x) (vertical m d) =
      -flat x (b m d) * flat x (vertical m d) + flat x (s m d) * flat x (v m d) := by
  rw [read_z,read_b,read_z,read_s,read_v]
  simp [drift,stack,stage,turns,planeRate,freq,Body.planes,Body.front]

end Positions
end FixedInput
