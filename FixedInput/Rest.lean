module

public import FixedInput.Front
public import FixedInput.Exact

/-! Exact return of the driver with uniform approximation in the
remaining blocks. The proof passes to the limit only in the continuous
endpoint formula. No infinite word is used as a control. -/
@[expose] public section
noncomputable section
open GC Set Filter Topology
namespace FixedInput
open Plan

abbrev Scale := ↥(Icc (0:ℝ) 1)

theorem small_scale {p : Scale → Prop} (h : ∀ᶠ r in 𝓝 (0:Scale), p r) :
    ∃ r : Scale, 0 < r.val ∧ p r := by
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp h
  let r : Scale := ⟨min (δ/2) 1,by constructor; positivity; exact min_le_right ..⟩
  have hr : 0 < r.val := by simp [r,hδ]
  refine ⟨r,hr,hd ?_⟩
  change dist r.val (0:ℝ) < δ
  rw [Real.dist_eq,sub_zero,abs_of_pos hr]
  exact lt_of_le_of_lt (min_le_left ..) (by linarith)

variable {m : ℕ} {N P E : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Type} [TopologicalSpace K] {μ C : ℝ}
  {f : ℝ → Frame m N P × E → Frame m N P × E}

def RestMove (f : ℝ → Frame m N P × E → Frame m N P × E) (C μ : ℝ) (x y : K → E) :=
  ∀ s : Set (K × E), IsOpen s → (∀ k, (k,y k) ∈ s) →
    ∃ w : Plan K, Nice C w ∧ ∀ k,
      (act f w k (rest m N P μ,x k)).1 = rest m N P μ ∧
      (k,(act f w k (rest m N P μ,x k)).2) ∈ s

variable [FiniteDimensional ℝ N] [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]

theorem RestMove.trans {x y z : K → E} {e : N ≃L[ℝ] Vec m} {L : N →L[ℝ] P}
    (hf : Regular f) (hproj : Respects f (frame e L) Prod.fst)
    (h : RestMove f C μ x y) (h' : RestMove f C μ y z) : RestMove f C μ x z := by
  intro s hs hz
  obtain ⟨w,hw,he⟩ := h' s hs hz
  let r := rest m N P μ
  let g := fun p : K × E => (p.1,(act f w p.1 (r,p.2)).2)
  have hg : Continuous g := continuous_fst.prodMk
    (hw.act_cont hf continuous_fst (continuous_const.prodMk continuous_snd)).snd
  obtain ⟨v,hv,ha⟩ := h _ (hs.preimage hg) (fun k => (he k).2)
  refine ⟨v++w,hv.append hw,fun k => ?_⟩
  rw [act_append]
  constructor
  · rw [hproj.act,(ha k).1]
    exact (hproj.act w k (r,y k)).symm.trans (he k).1
  · let a := act f v k (r,x k)
    have hh : (r,a.2) = a := Prod.ext (ha k).1.symm rfl
    have h' : (k,(act f w k (r,a.2)).2) ∈ s := (ha k).2
    rwa [hh] at h'

/-- Prepare a small front displacement, hold for possibly divergent
time and return. The middle map on the passive coordinates is exactly
Φ for *every* positive scale. -/
theorem operate [CompactSpace K] {e : N ≃L[ℝ] Vec m} {L : N →L[ℝ] P}
    (hL : Function.Surjective L) (hf : Regular f)
    (proj : Respects f (frame e L) Prod.fst) (hc : |μ| < C)
    (still : ∀ z, f μ (rest m N P μ,z) = 0)
    {p : K × Scale → Frame m N P} (hp : Continuous p)
    (hq : ∀ b, (p b).1.1 = bias m μ) (h0 : ∀ k, p (k,0) = rest m N P μ)
    {Φ : K × E → E} (hΦ : Continuous Φ) (T : Scale → ℝ)
    (step : ∀ k i, 0 < i.val → 0 ≤ T i ∧ ∀ z,
      go f μ (T i) (p (k,i),z) = (p (k,i),Φ (k,z)))
    {x : K → E} (hx : Continuous x) :
    RestMove f C μ x (fun k => Φ (k,x k)) := by
  let r := rest m N P μ
  have hr : Continuous (fun _ : K × Scale => r) := continuous_const
  obtain ⟨v,hv,mv,qv⟩ := aligned e L hL hc hr hp (fun _ => rfl) hq
  obtain ⟨w,hw,mw,qw⟩ := aligned e L hL hc hp hr hq (fun _ => rfl)
  let a := fun b : K × Scale => act f v b (r,x b.1)
  let y := fun b : K × Scale => act f w b (p b,Φ (b.1,(a b).2))
  have ha : Continuous a := hv.act_cont hf continuous_id (hr.prodMk (hx.comp continuous_fst))
  have hy : Continuous y := hw.act_cont hf continuous_id
    (hp.prodMk (hΦ.comp (continuous_fst.prodMk ha.snd)))
  have eq (k : K) : y (k,0) = (r,Φ (k,x k)) := by
    have h₁ : a (k,0) = (r,x k) := (qv (k,0) rfl (h0 k)).fixes hf (still _)
    have h₂ := (qw (k,0) (h0 k) rfl).fixes hf (still (Φ (k,x k)))
    simp only [y,h₁,h0]
    exact h₂
  intro s hs hh
  obtain ⟨i,hi,good⟩ := small_scale (p := fun i => ∀ k, (k,(y (k,i)).2) ∈ s)
    (near_all (p := fun k i => (k,(y (k,i)).2) ∈ s)
      (hs.preimage (continuous_fst.prodMk hy.snd)) (by simpa [eq] using hh))
  have key : Continuous (fun k : K => (k,i)) := continuous_id.prodMk continuous_const
  by_cases hK : Nonempty K
  · have ht := (step hK.some i hi).1
    have hb := one (K := K) (continuous_const (y := μ)) ht (fun _ => hc.le)
    refine ⟨_ ,((hv.bind key).append hb).append (hw.bind key),fun k => ?_⟩
    have h1 : (a (k,i)).1 = p (k,i) := (proj.act v (k,i) (r,x k)).trans (mv (k,i))
    have h2 : a (k,i) = (p (k,i),(a (k,i)).2) := Prod.ext h1 rfl
    simp only [act_append,act_bind,act_cons,act_nil]
    change (act f w (k,i) (go f μ (T i) (a (k,i)))).1 = r ∧
      (k,(act f w (k,i) (go f μ (T i) (a (k,i)))).2) ∈ s
    rw [h2,(step k i hi).2]
    exact ⟨(proj.act w (k,i) _).trans (mw (k,i)),good k⟩
  · exact ⟨[],nil C,fun k => (hK ⟨k⟩).elim⟩

end FixedInput
