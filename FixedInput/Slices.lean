module

public import FixedInput.Duration

/-! Affine families of durations, with rational coefficients and fixed signs.
The strict margin is uniform on the parameter cube. -/
@[expose] public section
noncomputable section
open GC GC.Cert Set Filter Function Metric
open scoped Topology
namespace FixedInput.Upper

variable {n m k : ℕ} {F : Vec m → Vec n → Vec n} {p q : Vec n}

theorem linearize (hf : JointAnalytic F) (h : Global (two F)) (p q : Vec n) :
    ∃ k, ∃ s : Fin k → Bool, ∃ d : Vec k, ∃ L : Vec n →L[ℝ] Vec k,
      ∀ᶠ v in 𝓝 (0 : Vec n), ∃ y, Run F p (List.ofFn (fixed s (d + L v))) y ∧
        ‖y - q - v‖ ≤ (1/2:ℝ) * ‖v‖ := by
  obtain ⟨k,s,d,hd,hr⟩ := regular hf h p q
  let D := fderiv ℝ (atTime F p s) d
  obtain ⟨l,hl⟩ := D.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hr)
  let L : Vec n →L[ℝ] Vec k := l.toContinuousLinearMap
  let B := fun v => d + L v
  have h0 : B 0 = d := by simp [B]
  have hB : HasFDerivAt B L 0 := L.hasFDerivAt.const_add d
  have hb : Run F p (List.ofFn (fixed s (B 0))) q := by rwa [h0]
  obtain ⟨df,hf'⟩ := smoothTime hf hb
  have fd := (df.differentiableAt (by decide)).hasFDerivAt.comp 0 hB
  have hid : (fderiv ℝ (atTime F p s) (B 0)).comp L = ContinuousLinearMap.id ℝ (Vec n) := by
    rw [h0]
    ext1 v
    exact DFunLike.congr_fun hl v
  rw [hid] at fd
  have e : atTime F p s (B 0) = q := hb.finish_eq hf.fixed
  refine ⟨k,s,d,L,?_⟩
  filter_upwards [hB.continuousAt.tendsto.eventually hf',
    fd.isLittleO.def (show (0:ℝ) < 1/2 by norm_num)] with v hv he
  exact ⟨_,hv,by simpa only [comp_apply,e,sub_zero,ContinuousLinearMap.id_apply] using he⟩

abbrev Dur (n k : ℕ) := Vec k × (Fin n → Vec k)
abbrev RatDur (n k : ℕ) := (Fin k → Fr) × (Fin n → Fin k → Fr)

def realDur : RatDur n k → Dur n k :=
  Prod.map (Pi.map (fun _ => Fr.val)) (Pi.map (fun _ => Pi.map (fun _ => Fr.val)))

def times (c : Dur n k) (w : Vec n) := c.1 + ∑ i, w i • c.2 i

theorem denseDur : DenseRange (realDur (n := n) (k := k)) :=
  (DenseRange.piMap (fun _ => Fr.dense)).prodMap
    (DenseRange.piMap fun _ => DenseRange.piMap fun _ => Fr.dense)

/-- Perturb only the duration table inside an open set of good words. -/
theorem rationalTime (hf : JointAnalytic F) (h : Global (two F)) (p q : Vec n) :
    ∃ j k, ∃ s : Fin k → Bool, ∃ d : RatDur n k, ∀ w, ‖w‖ ≤ 1 →
      Tracks F p q (mesh j) (fixed s (times (realDur d) w)) w := by
  obtain ⟨k,s,d,L,hL⟩ := linearize hf h p q
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hL
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hε
  let ρ := mesh j
  have hρ : 0 < ρ := mesh_pos _
  let c : Dur n k := (d,fun i => L (ρ • Pi.single i 1))
  have e (w : Vec n) : times c w = d + L (ρ • w) := by
    have hw : ∑ i : Fin n, w i • (ρ • (Pi.single i 1 : Vec n)) = ρ • w := by
      funext t
      simp [Finset.sum_apply, Pi.single_apply, mul_ite, mul_comm]
    rw [← hw,map_sum]
    simp [times,c]
  let U := closedBall (0 : Vec n) 1
  let O := {z : Dur n k × Vec n | Tracks F p q ρ (fixed s (times z.1 z.2)) z.2}
  have hc : Continuous (fun z : Dur n k × Vec n => fixed (m := m) s (times z.1 z.2)) := by
    unfold fixed times
    fun_prop
  have ho : IsOpen O := (hf.tracks_open p q ρ).preimage (hc.prodMk continuous_snd)
  have sub : {c} ×ˢ U ⊆ O := by
    rintro ⟨b,w⟩ ⟨rfl : b = c,hw⟩
    have hle : ‖ρ • w‖ ≤ ρ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hρ]
      apply mul_le_of_le_one_right hρ.le
      simpa [U,mem_closedBall] using hw
    have hm : ρ • w ∈ ball (0 : Vec n) ε := by
      rw [mem_ball,dist_zero_right]
      exact hle.trans_lt hj
    obtain ⟨y,hr,he⟩ := hb hm
    change Tracks F p q ρ (fixed s (times c w)) w
    rw [e]
    exact ⟨y,hr,by linarith⟩
  obtain ⟨V,W,hv,_,hV,hW,hVW⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) ho sub
  obtain ⟨b,hb⟩ := denseDur.exists_mem_open hv ⟨_,hV (mem_singleton _)⟩
  exact ⟨j,k,s,b,fun w hw => hVW (show (realDur b,w) ∈ V ×ˢ W from
    ⟨hb,hW (by simpa [U,mem_closedBall] using hw)⟩)⟩

end FixedInput.Upper
