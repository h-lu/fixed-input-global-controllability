module

public import FixedInput.Flow

/-! Uniform estimates at a compact set of parameters. A neighbourhood
of the graph allows an arbitrary subsequent continuous map. -/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace FixedInput

theorem near_compact {K X : Type} [TopologicalSpace K] [TopologicalSpace X]
    {s : Set K} (hs : IsCompact s) {x : X} {p : K → X → Prop}
    (ho : IsOpen {z : K × X | p z.1 z.2}) (h : ∀ k ∈ s, p k x) :
    ∀ᶠ y in 𝓝 x, ∀ k ∈ s, p k y := by
  obtain ⟨u,v,_,hv,hu,hv',hsub⟩ := generalized_tube_lemma hs
    (isCompact_singleton (x := x)) ho (by
      rintro ⟨k,y⟩ ⟨hk,hy⟩
      exact (show y = x from hy).symm ▸ h k hk)
  filter_upwards [hv.mem_nhds (hv' (mem_singleton x))] with y hy k hk
  exact hsub (show (k,y) ∈ u ×ˢ v from ⟨hu hk,hy⟩)

theorem near_all {K X : Type} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace X]
    {x : X} {p : K → X → Prop} (ho : IsOpen {z : K × X | p z.1 z.2}) (h : ∀ k, p k x) :
    ∀ᶠ y in 𝓝 x, ∀ k, p k y := by
  simpa using near_compact (p := p) isCompact_univ ho (x := x) (fun k _ => h k)

variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

omit [NormedSpace ℝ E] in
theorem graph_tube {K : Type} [TopologicalSpace K] [CompactSpace K] {x : K → E}
    (hx : Continuous x) {s : Set (K × E)} (hs : IsOpen s) (h : ∀ k, (k,x k) ∈ s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k y, dist y (x k) < δ → (k,y) ∈ s := by
  have h' := near_all (x := (0 : E)) (p := fun k y => (k,x k+y) ∈ s)
    (hs.preimage (continuous_fst.prodMk ((hx.comp continuous_fst).add continuous_snd)))
    (by simpa)
  obtain ⟨δ,hδ,hD⟩ := Metric.eventually_nhds_iff.mp h'
  refine ⟨δ,hδ,fun k y hy => ?_⟩
  rw [dist_eq_norm] at hy
  have he := hD (y := y-x k) (by simpa using hy) k
  simpa using he

/-- Uniform first-order cancellation, including the zero step. -/
theorem uniform_flat {g : E × ℝ → D} (hg : ContDiff ℝ 1 g)
    {s : Set E} (hs : IsCompact s) (h0 : ∀ p ∈ s, g (p,0) = 0)
    (hd : ∀ p ∈ s, HasDerivAt (fun t => g (p,t)) 0 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ s, ∀ t : ℝ, 0 ≤ t → t < δ → ‖g (p,t)‖ ≤ ε*t := by
  let d := fun z => fderiv ℝ g z (0,1)
  have hc : Continuous d := (hg.continuous_fderiv_apply one_ne_zero).comp
    (continuous_id.prodMk continuous_const)
  have hder (p : E) (t : ℝ) : HasDerivAt (fun r => g (p,r)) (d (p,t)) t :=
    ((hg.differentiable (by simp) (p,t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t p).prodMk (hasDerivAt_id' t)))
  have h := near_compact (x := (0 : ℝ)) (p := fun k t => ‖d (k,t)‖ < ε) hs
    (isOpen_lt hc.norm continuous_const) (by
      intro k hk
      rwa [(hder k 0).unique (hd k hk),norm_zero])
  obtain ⟨δ,hδ,hD⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨δ,hδ,fun k hk t ht ht' => ?_⟩
  have hu := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := 0) (b := t) (f' := fun u => d (k,u))
    (fun u _ => (hder k u).hasDerivWithinAt) (C := ε)
    (fun u hu => (hD (y := u) (by simpa [Real.dist_eq,abs_of_nonneg hu.1] using hu.2.trans ht') k hk).le) t (right_mem_Icc.mpr ht)
  simpa [h0 k hk] using hu

end FixedInput
