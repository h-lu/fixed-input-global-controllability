module

public import FixedInput.Core

/-! The obstruction holds for every absolutely continuous solution and
an almost everywhere amplitude bound. Integrate from the last point in
the sublevel set. This needs no differentiability of the input. -/
@[expose] public section
noncomputable section
open GC GC.Test Real MeasureTheory Set Metric
open scoped Topology
namespace FixedInput

theorem below {a b K : ℝ} {v : ℝ → ℝ} (hab : a ≤ b)
    (hv : AbsolutelyContinuousOnInterval v a b) (ha : v a ≤ K)
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), K < v t → deriv v t ≤ 0) : v b ≤ K := by
  have hc : ContinuousOn v (Icc a b) := by simpa [uIcc_of_le hab] using hv.continuousOn
  have hS : IsCompact (Icc a b ∩ v ⁻¹' Iic K) :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      inter_subset_left
  obtain ⟨s,⟨⟨hs,ht⟩,hsK⟩,hmax⟩ := hS.exists_isGreatest ⟨a,⟨le_rfl,hab⟩,ha⟩
  have hvs : AbsolutelyContinuousOnInterval v s b :=
    hv.mono (by rw [uIcc_of_le ht,uIcc_of_le hab]; exact Icc_subset_Icc_left hs)
  have hle : (∫ t in s..b, deriv v t) ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht]
    apply integral_nonpos_of_ae
    have hsub : Ioc s b ⊆ Icc a b :=
      Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hd,
      ae_restrict_mem measurableSet_Ioc] with t h ht'
    exact h (lt_of_not_ge (fun hk => ht'.1.not_ge (hmax ⟨hsub ht',hk⟩)))
  rw [hvs.integral_deriv_eq_sub] at hle
  exact (sub_nonpos.mp hle).trans hsK

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem ac_comp {a b : ℝ} {x : ℝ → E} {f : E → F} (hf : ContDiff ℝ 1 f)
    (hx : AbsolutelyContinuousOnInterval x a b) : AbsolutelyContinuousOnInterval (f ∘ x) a b := by
  obtain ⟨R,hR⟩ := isCompact_uIcc.exists_bound_of_continuousOn hx.continuousOn
  obtain ⟨_,h⟩ := hf.contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_closedBall (0 : E) R) (isCompact_closedBall ..)
  exact h.comp_absolutelyContinuousOnInterval (fun _ ht => mem_closedBall_zero_iff.mpr (hR _ ht)) hx

theorem scalar_obstruction {f : ℝ → E → E} {C K : ℝ} (V : E → ℝ)
    (hs : ContDiff ℝ 1 V) (h0 : V 0 < K) (hx : ∃ x, K < V x)
    (hd : ∀ x u, |u| ≤ C → K < V x → fderiv ℝ V x (f u x) ≤ 0) :
    Obstruction f C := by
  refine ⟨{x | V x ≤ K},isClosed_le hs.continuous continuous_const,
    mem_interior_iff_mem_nhds.mpr ?_,?_,?_⟩
  · exact hs.continuous.continuousAt.preimage_mem_nhds (Iic_mem_nhds h0)
  · obtain ⟨x,hx⟩ := hx
    intro he
    exact hx.not_ge (show x ∈ {x | V x ≤ K} from he.symm ▸ mem_univ x)
  rintro a b hab u x hu ⟨hac,hx⟩ ha
  apply below (v := V ∘ x) hab (ac_comp hs hac) ha
  filter_upwards [hu,hx] with t ht ht'
  intro h
  rw [((hs.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt _ ht').deriv]
  exact hd _ _ ht h

/-- Pull the core barrier back through any smooth readout of V with the
stated pointwise equation. The velocity need not be an admissible input. -/
theorem core_obstruction {d l e : ℕ} {C : ℝ} (T : Table d l)
    (hc : 0 ≤ C) (h : ¬Good e C) (f : ℝ → E → E) (V : E → ℝ)
    (hs : ContDiff ℝ 1 V) (h0 : V 0 = 0) (hv : Function.Surjective V)
    (hd : ∀ x u, ∃ X p,
      fderiv ℝ V x (f u x) = (core T (prime e) u p (X,0,V x)).2.2) :
    Obstruction f C := by
  obtain ⟨K,hK,hh⟩ := force_ceiling T hc h
  obtain ⟨y,hy⟩ := hv (K+1)
  apply scalar_obstruction (K := K) V hs (by rwa [h0]) ⟨y,by linarith⟩
  intro x u hu hx
  obtain ⟨X,p,hp⟩ := hd x u
  rw [hp]
  simp only [core,rhs]
  linarith [hh X.1 X.2.1 X.2.2 p.s p.a p.v p.w u hu,
    mul_le_mul_of_nonneg_right hx.le (sq_nonneg p.s)]

end FixedInput
