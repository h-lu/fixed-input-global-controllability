module

public import FixedInput.Rotor
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-! A finite-dimensional cone containing an affine arithmetic ray in
each direction is the whole space. Its points are actual increments. -/
@[expose] public section
noncomputable section
open Set Filter Topology
namespace FixedInput

theorem cone_full {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (s : Set E)
    (ha : ∀ x ∈ s, ∀ y ∈ s, x+y ∈ s)
    (hm : ∀ x ∈ s, ∀ r : ℝ, 0 ≤ r → r • x ∈ s)
    (hr : ∀ x : E, ∃ y, ∀ n : ℕ, y + (n:ℝ) • x ∈ s) :
    ∀ x, x ∈ s := by
  have hc : Convex ℝ s := fun x hx y hy a b h1 h2 _ =>
    ha _ (hm x hx a h1) _ (hm y hy b h2)
  have hd : closure s = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨y,hy⟩ := hr x
    have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ • y + x) atTop (𝓝 x) := by
      simpa using ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.smul
        (tendsto_const_nhds (x := y))).add (tendsto_const_nhds (x := x))
    apply mem_closure_of_tendsto ht
    filter_upwards [eventually_gt_atTop 0] with n hn
    simpa only [smul_add,inv_smul_smul₀ (by positivity : (n:ℝ) ≠ 0)] using
      hm _ (hy n) (n:ℝ)⁻¹ (by positivity)
  have htop : affineSpan ℝ s = ⊤ := by
    have hsub := closure_minimal (subset_affineSpan ℝ s)
      (affineSpan ℝ s).isClosed_of_finiteDimensional
    rw [hd] at hsub
    exact top_unique (fun _ _ => hsub (mem_univ _))
  have h := hc.interior_closure_eq_interior_of_nonempty_interior
    (hc.interior_nonempty_iff_affineSpan_eq_top.mpr htop)
  rw [hd,interior_univ] at h
  exact fun x => interior_subset (h ▸ mem_univ x)

end FixedInput
