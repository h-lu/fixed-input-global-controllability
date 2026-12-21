module

public import FixedInput.Triangle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! Measurable forcing. Only the scalar primitive is differentiated
almost everywhere. Subtracting its contribution leaves a classical ODE. -/
@[expose] public section
noncomputable section
open GC Set MeasureTheory Filter Topology
namespace FixedInput

theorem Admissible.localInt {u : ℝ → ℝ} (hu : Admissible u) :
    LocallyIntegrable u volume := by
  rw [locallyIntegrable_iff]
  intro s hs
  obtain ⟨a,ha⟩ := hs.bddBelow
  obtain ⟨b,hb⟩ := hs.bddAbove
  obtain ⟨M,hM⟩ := hu.2 a b
  apply IntegrableOn.mono_set _ (show s ⊆ Icc a b from fun _ h => ⟨ha h,hb h⟩)
  exact IntegrableOn.of_bound isCompact_Icc.measure_lt_top
    hu.1.restrict.aestronglyMeasurable M (by simpa [Real.norm_eq_abs] using hM)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem displacement {u : ℝ → ℝ} (hu : Admissible u) (v : E) (a : ℝ) :
    ∃ b : ℝ → E, b a = 0 ∧ Continuous b ∧
      (∀ s t, AbsolutelyContinuousOnInterval b s t) ∧
      ∀ᵐ t : ℝ, HasDerivAt b (u t • v) t := by
  have hi (s t : ℝ) : IntervalIntegrable u volume s t :=
    intervalIntegrable_iff.mpr
      ((hu.localInt.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  refine ⟨fun t => (∫ z in a..t, u z) • v, by simp,
    (intervalIntegral.continuous_primitive hi a).smul continuous_const,?_,?_⟩
  · intro s t
    have h := (hi s t).absolutelyContinuousOnInterval_intervalIntegral
      (left_mem_uIcc (a := s) (b := t))
    have h' : AbsolutelyContinuousOnInterval (fun b => ∫ z in a..b, u z) s t := by
      have he : (fun b => ∫ z in a..b, u z) =
          (fun _ => ∫ z in a..s, u z) + fun b => ∫ z in s..b, u z :=
        funext fun b => (intervalIntegral.integral_add_adjacent_intervals
          (hi a s) (hi s b)).symm
      rw [he]
      exact contDiff_const.contDiffOn.absolutelyContinuousOnInterval.add h
    exact ((ContinuousLinearMap.id ℝ ℝ).smulRight v).lipschitzWith.comp_absolutelyContinuousOnInterval h'
  · filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hu.localInt] with t ht
    exact (ht a).smul_const v

theorem curve_ac {x y : ℝ → E} (hy : Continuous y) (hx : ∀ t, HasDerivAt x (y t) t)
    (s t : ℝ) : AbsolutelyContinuousOnInterval x s t := by
  have hd : ContDiff ℝ 1 x := contDiff_one_iff_deriv.mpr
    ⟨fun r => (hx r).differentiableAt,by rwa [show deriv x = y from
      funext (fun r => (hx r).deriv)]⟩
  exact hd.contDiffOn.absolutelyContinuousOnInterval

theorem all_classical [CompleteSpace E] {x : ℝ → E} {v : E → E} (hv : Continuous v)
    {u : ℝ → ℝ} {w : E}
    (hx : ∀ s t, s ≤ t → SolvesOn (fun z p => v p + z • w) u x s t)
    {b : ℝ → E} (hac : ∀ s t, AbsolutelyContinuousOnInterval b s t)
    (hb : ∀ᵐ r : ℝ, HasDerivAt b (u r • w) r) (r : ℝ) :
    HasDerivAt (x-b) (v (x r)) r := by
  let s := r-1
  let t := r+1
  have hsr : s < r := by unfold s; linarith
  have hrt : r < t := by unfold t; linarith
  have hst := (hsr.trans hrt).le
  obtain ⟨ha,hd⟩ := hx s t hst
  have hc : ContinuousOn x (Icc s t) := by simpa [uIcc_of_le hst] using ha.continuousOn
  apply HasDerivWithinAt.hasDerivAt _ (Icc_mem_nhds hsr hrt)
  refine classical_rhs (hv.comp_continuousOn hc) hst (ha.sub (hac s t)) ?_ r ⟨hsr.le,hrt.le⟩
  filter_upwards [hb,(ae_restrict_iff' measurableSet_Icc).mp hd] with z hz hdz
  intro h
  simpa only [Function.comp_apply,add_sub_cancel_right] using
    (hdz (Ioo_subset_Icc_self h)).sub hz

theorem Tower.complete [CompleteSpace E] {f : E → E}
    (hf : Tower f) (hc : Continuous f) (w : E) :
    CompleteFlow (fun z p => f p + z • w) := by
  intro u hu a p
  obtain ⟨b,h0,hb,hac,hd⟩ := displacement hu w a
  obtain ⟨x,hx,huniq⟩ := hf b hb a p
  have hxc : Continuous x := continuous_iff_continuousAt.mpr fun t =>
    (hx.2 t).continuousAt
  refine ⟨x+b,⟨by simp [hx.1,h0],fun s t _ => ?_⟩,?_⟩
  · refine ⟨(curve_ac (hc.comp (hxc.add hb)) hx.2 s t).add (hac s t),?_⟩
    apply ae_restrict_of_ae
    filter_upwards [hd] with z hz
    exact (hx.2 z).add hz
  intro y hy
  apply sub_eq_iff_eq_add.mp
  apply huniq
  refine ⟨by simp [hy.1,h0],fun t => ?_⟩
  simpa only [Pi.sub_apply,sub_add_cancel] using all_classical hc hy.2 hac hd t

end FixedInput
