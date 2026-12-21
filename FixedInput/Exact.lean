module

public import FixedInput.Switch
public import FixedInput.Plan
import FixedPointTheorems.brouwer

/-! Composition, removal of relaxed pulses and exact terminal steering. -/
@[expose] public section
noncomputable section
open GC Set Metric
namespace FixedInput
open Plan
variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {K : Type} [TopologicalSpace K]
  {f : ℝ → E → E} {g : ℝ → D → D} {C : ℝ} {x y z : K → E}

/-- Approximation in every open neighbourhood of the terminal graph. -/
def Transfer (f : ℝ → E → E) (C : ℝ) (x y : K → E) : Prop :=
  ∀ s : Set (K × E), IsOpen s → (∀ k, (k,y k) ∈ s) →
    ∃ w : Plan K, Nice C w ∧ ∀ k, (k,act f w k (x k)) ∈ s

def Uniformly (f : ℝ → E → E) (C : ℝ) : Prop :=
  ∀ {K : Type} [TopologicalSpace K] [CompactSpace K] (x y : K → E),
    Continuous x → Continuous y → Transfer f C x y

theorem Transfer.of_plan {w : Plan K} (hw : Nice C w)
    (h : ∀ k, act f w k (x k) = y k) : Transfer f C x y := by
  intro s _ hs
  exact ⟨w,hw,fun k => by rw [h]; exact hs k⟩

theorem Transfer.refl (f : ℝ → E → E) (C : ℝ) (x : K → E) : Transfer f C x x :=
  of_plan (nil C) (fun _ => rfl)

theorem Transfer.trans [FiniteDimensional ℝ E] (hf : Regular f)
    (h : Transfer f C x y) (h' : Transfer f C y z) : Transfer f C x z := by
  intro s hs hz
  obtain ⟨w,hw,ha⟩ := h' s hs hz
  let P := fun p : K × E => (p.1,act f w p.1 p.2)
  have hp : Continuous P := continuous_fst.prodMk (hw.act_cont hf continuous_fst continuous_snd)
  obtain ⟨v,hv,hb⟩ := h _ (hs.preimage hp) ha
  refine ⟨v++w,hv.append hw,fun k => ?_⟩
  rw [act_append]
  exact hb k

theorem Uniformly.map {π : E → D} (h : Uniformly f C) (hp : Respects f g π)
    (hc : Continuous π) (σ : D → E) (hd : Continuous σ)
    (hinv : Function.RightInverse σ π) : Uniformly g C := by
  intro K _ _ x y hx hy s hs hz
  have ho := hs.preimage (continuous_fst (Y := E) |>.prodMk (hc.comp continuous_snd))
  obtain ⟨w,hw,ha⟩ := h _ _ (hd.comp hx) (hd.comp hy) _ ho
    (by intro k; simpa [hinv _] using hz k)
  refine ⟨w,hw,fun k => ?_⟩
  have h' : (k,π (act f w k (σ (x k)))) ∈ s := ha k
  rwa [hp.act,hinv] at h'

variable [FiniteDimensional ℝ E]

theorem Regular.switch_plan (hf : Regular f) (ha : JointAnalytic f) (hc : 0 < C)
    (mix : Mixing f C) [CompactSpace K] (hx : Continuous x)
    {w : Plan K} (hw : Nice C w) {s : Set (K × E)} (hs : IsOpen s)
    (h : ∀ k, (k,act f w k (x k)) ∈ s) :
    ∃ y : K → E, Continuous y ∧ ∀ k,
      (∃ T, Reach (pairField f C) (x k) T (y k)) ∧ (k,y k) ∈ s := by
  induction w generalizing x with
  | nil => exact ⟨x,hx,fun k => ⟨⟨0,Reach.refl _ _⟩,h k⟩⟩
  | cons a w ih =>
    obtain ⟨hu,ht,hb⟩ := hw a List.mem_cons_self
    let P := fun p : K × E => (p.1,act f w p.1 p.2)
    have hp : Continuous P :=
      continuous_fst.prodMk (hw.tail.act_cont hf continuous_fst continuous_snd)
    obtain ⟨δ,hδ,hd⟩ := graph_tube (hf.apply hu (continuous_const (y := a.2)) hx)
      (hs.preimage hp) h
    obtain ⟨q,hq,hm⟩ := hf.switch ha hc mix hx hu hb ht hδ
    obtain ⟨y,hy,hy'⟩ := ih hq hw.tail (fun k => hd k (q k) (hm k).2)
    refine ⟨y,hy,fun k => ?_⟩
    obtain ⟨⟨t,hr⟩,hs'⟩ := hy' k
    exact ⟨⟨_,(hm k).1.trans hr⟩,hs'⟩

/-- The fixed point lies in the parameter ball. Its switched endpoint
is exactly the desired point in every state coordinate. -/
theorem Uniformly.exact (h : Uniformly f C) (hf : Regular f) (ha : JointAnalytic f)
    (hc : 0 < C) (mix : Mixing f C) : Controls f C := by
  let := FiniteDimensional.proper ℝ E
  let := FiniteDimensional.completeSpace ℝ E
  rw [controls_iff (fun u => (hf.fixed u).continuous)]
  intro p q
  let K := closedBall q 1
  have hk : IsCompact K := isCompact_closedBall _ _
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let s := {z : K × E | dist z.2 z.1.val < 1}
  have hs : IsOpen s :=
    isOpen_lt (continuous_snd.dist (continuous_subtype_val.comp continuous_fst)) continuous_const
  obtain ⟨w,hw,hw'⟩ := h (fun _ : K => p) Subtype.val continuous_const
    continuous_subtype_val s hs (by intro k; simp [s])
  obtain ⟨y,hy,hy'⟩ := hf.switch_plan ha hc mix (continuous_const (y := p)) hw hs hw'
  have hm (k : K) : q + (k.val-y k) ∈ K := by
    have hdist : dist (y k) k.val < 1 := (hy' k).2
    rw [dist_comm,dist_eq_norm] at hdist
    simpa [K,mem_closedBall,dist_eq_norm] using hdist.le
  let A : C(K,K) := ⟨fun k => ⟨_,hm k⟩,
    (continuous_const.add (continuous_subtype_val.sub hy)).subtype_mk hm⟩
  obtain ⟨k,hk'⟩ := brouwer_fixed_point K (convex_closedBall ..) hk
    ⟨q,mem_closedBall_self zero_le_one⟩ A
  have he : q + (k.val-y k) = k.val := congrArg Subtype.val hk'
  have hq : y k = q := by
    apply sub_eq_zero.mp
    calc
      y k - q = k.val - (q + (k.val-y k)) := by abel
      _ = 0 := by rw [he,sub_self]
  obtain ⟨t,ht⟩ := (hy' k).1
  rw [hq] at ht
  obtain ⟨v,rfl,hv⟩ := ht
  exact ⟨_,hv.duration_nonneg,v,rfl,hv⟩

end FixedInput
