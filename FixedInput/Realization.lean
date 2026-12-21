module

public import FixedInput.Model

/-! A single layout and a single fixed integer vector polynomial
work for every program. No coefficient is chosen after the amplitude. -/
@[expose] public section
noncomputable section
open GC Set Filter Topology MeasureTheory
namespace FixedInput

theorem Obstruction.transport {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {f : ℝ → E → E} {g : ℝ → D → D}
    {C : ℝ} (h : Obstruction f C) (e : E ≃L[ℝ] D)
    (he : ∀ u x, g u x = e (f u (e.symm x))) : Obstruction g C := by
  obtain ⟨S,hS,h0,hne,h⟩ := h
  refine ⟨e.symm ⁻¹' S,hS.preimage e.symm.continuous,?_,?_,?_⟩
  · apply mem_interior_iff_mem_nhds.mpr
    apply e.symm.continuous.continuousAt.preimage_mem_nhds
    simpa using mem_interior_iff_mem_nhds.mp h0
  · intro hu
    apply hne
    apply Set.eq_univ_of_forall
    intro y
    have hy : e y ∈ e.symm ⁻¹' S := hu.symm ▸ mem_univ (e y)
    simpa using hy
  · intro a b hab u x hu hx ha
    apply h a b hab u (e.symm ∘ x) hu _ ha
    refine ⟨e.symm.toContinuousLinearMap.lipschitzWith.comp_absolutelyContinuousOnInterval hx.1,?_⟩
    filter_upwards [hx.2] with t ht
    rw [he] at ht
    simpa using e.symm.hasFDerivAt.comp_hasDerivAt t ht

namespace Positions
variable {m d l k : ℕ} {T : Table d l} {e : Acc d ≃L[ℝ] Vec m}
  (A : Expansion m T) (o : Layout m d k)
set_option maxRecDepth 4000

theorem realize (he : IntegralWiring e) :
    ∃ M : Model k, ∀ a x,
      M.member a x = o.transform (drift e A (prime a) (o.transform.symm x)) := by
  let D := fun x => o.transform (drift e A 0 (o.transform.symm x))
  have hz : D 0 = 0 := by simp [D,drift_zero]
  have hd := o.direct_rows (drift_rows A he o.inverse_rows)
  have hr (x) : D x (o.perm (vertical m d)) =
      -x (o.perm (b m d)) * x (o.perm (vertical m d)) +
        x (o.perm (s m d)) * x (o.perm (v m d)) := by
    unfold D
    rw [o.away off_z,row,o.away_inv off_b,o.away_inv off_z,o.away_inv off_s,o.away_inv off_v]
  have hib : u m d ≠ b m d := by intro h; cases h
  have his : u m d ≠ s m d := by intro h; cases h
  have hiv : u m d ≠ v m d := by intro h; cases h
  obtain ⟨M,hi,hj,hr',hD⟩ := model_of_rows
    (o.perm (u m d)) (o.perm (horizontal m d)) (o.perm (vertical m d))
    (o.perm (b m d)) (o.perm (s m d)) (o.perm (v m d))
    (o.perm.injective.ne apart.1) (o.perm.injective.ne apart.2.1)
    (o.perm.injective.ne apart.2.2) (o.off off_u) (o.off off_h) (o.off off_z)
    (o.perm.injective.ne hib) (o.perm.injective.ne his) (o.perm.injective.ne hiv)
    D hd hz hr
  refine ⟨M,fun a x => ?_⟩
  rw [Model.member,hi,hj,hr',hD,drift_change,map_add,bump_flat,o.away_inv off_u,o.away_inv off_h]

end Positions
end FixedInput
