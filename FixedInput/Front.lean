module

public import FixedInput.Recipes

/-! Exact steering of the first three blocks. At a fixed mean,
preparation and return become constant words at zero displacement. -/
@[expose] public section
noncomputable section
open GC Real
namespace FixedInput
open Plan

variable {m : ℕ} {N P : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ N]
  [FiniteDimensional ℝ P] (e : N ≃L[ℝ] Vec m) (L : N →L[ℝ] P)

theorem qLaw (m : ℕ) : PulseLaw 0 (@QPulse m) := by
  refine ⟨fun _ => (add_zero _).symm,(fun h h' => h.add h'),?_⟩
  intro x
  obtain ⟨w,hw,he⟩ := Rotor.all_kicks x
  exact ⟨w,hw,id,continuous_id,rfl,fun r _ => he r⟩

theorem nLaw (μ : ℝ) : PulseLaw μ (NPulse e μ) := by
  refine ⟨fun _ => Prod.ext rfl (add_zero _).symm,(fun h h' => h.add h'),?_⟩
  intro x
  obtain ⟨w,hw,he⟩ := jet_loops e x
  exact ⟨w,hw,sqrt,continuous_sqrt,sqrt_zero,fun _ hr => NPulse.scale he hr μ⟩

theorem pLaw (hL : Function.Surjective L) (μ : ℝ) : PulseLaw μ (PPulse e L μ) := by
  refine ⟨fun _ => Prod.ext rfl (add_zero _).symm,(fun h h' => h.add h'),?_⟩
  intro x
  obtain ⟨w,hw,he⟩ := frame_loops e L hL x
  exact ⟨w,hw,sqrt,continuous_sqrt,sqrt_zero,fun _ hr => PPulse.scale he hr μ⟩

def rest (m : ℕ) (N P : Type) [Zero N] [Zero P] (μ : ℝ) : Frame m N P :=
  ((bias m μ,0),0)

omit [FiniteDimensional ℝ N] [FiniteDimensional ℝ P] in
theorem rest_fixed (μ : ℝ) : frame e L μ (rest m N P μ) = 0 := by
  simp only [frame,jet,rest,observation_bias,map_zero]
  exact Prod.ext (Prod.ext (Rotor.centered (p := m+1) μ) rfl) rfl

theorem frame_q : Respects (frame e L) (Rotor.fly (m+1)) (fun z => z.1.1) := by
  intro u t x
  dsimp
  rw [frame_proj e L u t x,jet_proj e]

variable {K : Type} [TopologicalSpace K] [CompactSpace K] {C μ : ℝ}

theorem aligned (hL : Function.Surjective L) (hc : |μ| < C)
    {x y : K → Frame m N P} (hx : Continuous x) (hy : Continuous y)
    (hq : ∀ k, (x k).1.1 = bias m μ) (hr : ∀ k, (y k).1.1 = bias m μ) :
    ∃ w : Plan K, Nice C w ∧ (∀ k, act (frame e L) w k (x k) = y k) ∧
      ∀ k, x k = rest m N P μ → y k = rest m N P μ → Quiet w μ k := by
  let F := frame e L
  have hf := frame_regular e L
  have hj := jet_regular e
  obtain ⟨v,hv,qv,mv⟩ := (nLaw e μ).realize hc hx.fst.snd.neg
  obtain ⟨w,hw,qw,mw⟩ := (nLaw e μ).realize hc hy.fst.snd
  let a := fun k => act F v k (x k)
  let b := fun k => undo F w k (y k)
  have ha : Continuous a := hv.act_cont hf continuous_id hx
  have hb : Continuous b := hw.undo_cont hf continuous_id hy
  have ea (k : K) : (a k).1 = (bias m μ,0) := by
    rw [show (a k).1 = _ from (frame_proj e L).act v k (x k)]
    rw [show (x k).1 = (bias m μ,(x k).1.2) by rw [← hq k]]
    exact (mv k _).trans (Prod.ext rfl (add_neg_cancel _))
  have eb (k : K) : (b k).1 = (bias m μ,0) := by
    rw [show (b k).1 = _ from (frame_proj e L).undo w k (y k)]
    have he : act (jet e) w k (bias m μ,0) = (y k).1 :=
      (mw k 0).trans (Prod.ext (hr k).symm (zero_add _))
    rw [← he,undo_act hj]
  obtain ⟨u,hu,qu,mu⟩ := (pLaw e L hL μ).realize hc (hb.snd.sub ha.snd)
  refine ⟨v++u++w,(hv.append hu).append hw,fun k => ?_,fun k h1 h2 => ?_⟩
  · have he : act F u k (a k) = b k := by
      have h' : act F u k ((bias m μ,0),(a k).2) = ((bias m μ,0),(b k).2) :=
        (mu k _).trans (Prod.ext rfl (add_sub_cancel _ _))
      rwa [show ((bias m μ,(0:N)),(a k).2) = a k from Prod.ext (ea k).symm rfl,
        show ((bias m μ,(0:N)),(b k).2) = b k from Prod.ext (eb k).symm rfl] at h'
    rw [act_append,act_append]
    change act F w k (act F u k (a k)) = _
    rw [he]
    exact act_undo hf w k (y k)
  · have q1 := qv k (by simp [h1,rest])
    have q2 := qw k (by simp [h2,rest])
    refine (q1.append (qu k ?_)).append q2
    have e1 : a k = rest m N P μ := by
      simp only [a,h1,q1.fixes hf (rest_fixed e L μ),F]
    have e2 : b k = rest m N P μ := by
      unfold b
      rw [h2]
      simpa only [q2.fixes hf (rest_fixed e L μ),F] using undo_act hf w k (rest m N P μ)
    simp [e1,e2]

theorem fronts (hL : Function.Surjective L) (hc : 0 < C)
    {x y : K → Frame m N P} (hx : Continuous x) (hy : Continuous y) :
    ∃ w : Plan K, Nice C w ∧ ∀ k, act (frame e L) w k (x k) = y k := by
  have hc' : |(0:ℝ)| < C := by simpa
  let F := frame e L
  have hf := frame_regular e L
  obtain ⟨v,hv,_,mv⟩ := (qLaw m).realize hc' hx.fst.fst.neg
  obtain ⟨w,hw,_,mw⟩ := (qLaw m).realize hc' hy.fst.fst
  let a := fun k => act F v k (x k)
  let b := fun k => undo F w k (y k)
  have ha : Continuous a := hv.act_cont hf continuous_id hx
  have hb : Continuous b := hw.undo_cont hf continuous_id hy
  have ea (k : K) : (a k).1.1 = bias m 0 := by
    rw [bias_zero,show (a k).1.1 = _ from (frame_q e L).act v k (x k)]
    exact (mv k _).trans (add_neg_cancel _)
  have eb (k : K) : (b k).1.1 = bias m 0 := by
    rw [bias_zero,show (b k).1.1 = _ from (frame_q e L).undo w k (y k)]
    have he : act (Rotor.fly (m+1)) w k 0 = (y k).1.1 := (mw k 0).trans (zero_add _)
    change undo _ w k (y k).1.1 = _
    rw [← he,undo_act (Rotor.regular _)]
  obtain ⟨u,hu,mu,_⟩ := aligned e L hL hc' ha hb ea eb
  refine ⟨v++u++w,(hv.append hu).append hw,fun k => ?_⟩
  rw [act_append,act_append]
  change act F w k (act (frame e L) u k (a k)) = _
  rw [mu]
  exact act_undo hf w k _

end FixedInput
