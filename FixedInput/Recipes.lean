module

public import FixedInput.Impulse
public import FixedInput.Uniform

/-! Finite families of words on a compact parameter space. Positive
and negative basis directions have separate templates. Repeating
a uniformly small increment enforces the input bound. -/
@[expose] public section
noncomputable section
open GC Filter Set Topology
namespace FixedInput
open Plan

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ C : ℝ}
  {K : Type}

def Quiet (w : Plan K) (μ : ℝ) (k : K) := ∀ a ∈ w, a.1 k = μ

theorem Quiet.append {k : K} {v w : Plan K} (hv : Quiet v μ k) (hw : Quiet w μ k) :
    Quiet (v++w) μ k := fun a h => (List.mem_append.mp h).elim (hv a) (hw a)

theorem Quiet.fixes [FiniteDimensional ℝ E] {f : ℝ → E → E} (hf : Regular f)
    {k : K} {w : Plan K} (hw : Quiet w μ k) {x : E} (h : f μ x = 0) :
    act f w k x = x := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [act_cons,hw a List.mem_cons_self,hf.stationary h]
    exact ih fun b hb => hw _ (List.mem_cons_of_mem _ hb)

structure PulseLaw (μ : ℝ) (M : Word ℝ → E → Prop) : Prop where
  unit : M [] 0
  add : ∀ {v w x y}, M v x → M w y → M (v++w) (x+y)
  template : ∀ x, ∃ w, Forward w ∧ ∃ g : ℝ → ℝ, Continuous g ∧ g 0 = 0 ∧
    ∀ r : ℝ, 0 ≤ r → M (modulate μ (g r) w) (r • x)

namespace PulseLaw
variable {M : Word ℝ → E → Prop}

def Raw (μ : ℝ) (M : Word ℝ → E → Prop) (d : E → E) :=
  ∃ w : Plan E, (∀ a ∈ w, Continuous a.1 ∧ 0 ≤ a.2) ∧ Quiet w μ 0 ∧
    ∀ x, M (atKey w x) (d x)

theorem combine (h : PulseLaw μ M) {d d' : E → E}
    (h1 : Raw μ M d) (h2 : Raw μ M d') : Raw μ M (fun x => d x + d' x) := by
  obtain ⟨v,hv,qv,mv⟩ := h1
  obtain ⟨w,hw,qw,mw⟩ := h2
  refine ⟨v++w,fun a ha => (List.mem_append.mp ha).elim (hv a) (hw a),
    qv.append qw,fun x => ?_⟩
  simpa only [atKey,List.map_append] using h.add (mv x) (mw x)

theorem ray (h : PulseLaw μ M) (p : E) {r : E → ℝ} (hr : Continuous r)
    (h0 : r 0 = 0) (hp : ∀ x, 0 ≤ r x) : Raw μ M (fun x => r x • p) := by
  obtain ⟨w,hw,g,hg,hg0,hM⟩ := h.template p
  let v : Plan E := w.map fun a => (fun x => μ+g (r x)*a.1,a.2)
  refine ⟨v,?_,?_,fun x => ?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact ⟨continuous_const.add ((hg.comp hr).mul continuous_const),hw b hb⟩
  · intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    simp [h0,hg0]
  · simpa only [v,atKey,List.map_map,Function.comp_def,modulate] using hM _ (hp x)

theorem line (h : PulseLaw μ M) (p : E) {r : E → ℝ} (hr : Continuous r)
    (h0 : r 0 = 0) : Raw μ M (fun x => r x • p) := by
  have a := h.ray p (hr.max (continuous_const (y := 0))) (by simp [h0])
    (fun x => le_max_right ..)
  have b := h.ray (-p) (hr.neg.max (continuous_const (y := 0))) (by simp [h0])
    (fun x => le_max_right ..)
  have e : (fun x => max (r x) 0 • p + max (-r x) 0 • (-p)) = fun x => r x • p := by
    funext x
    rcases le_total 0 (r x) with hx|hx
    · simp [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx)]
    · simp [max_eq_right hx,max_eq_left (neg_nonneg.mpr hx)]
  rw [← e]
  exact h.combine a b

theorem all [FiniteDimensional ℝ E] (h : PulseLaw μ M) : Raw μ M id := by
  let B := Module.finBasis ℝ E
  have aux (s : Finset (Fin (Module.finrank ℝ E))) :
      Raw μ M (fun x => ∑ i ∈ s, B.repr x i • B i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨[],by simp,by simp [Quiet],fun x => by simpa [atKey] using h.unit⟩
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact h.combine (h.line (B i) (B.coord i).continuous_of_finiteDimensional
        (by simp)) ih
  simpa only [B.sum_repr,id_eq] using! aux Finset.univ

variable [TopologicalSpace K]

theorem repeat_plan (h : PulseLaw μ M) {r : K → E} {w : Plan K} (hw : Nice C w)
    (hm : ∀ k, M (atKey w k) (r k)) (n : ℕ) :
    ∃ v : Plan K, Nice C v ∧ (∀ k, Quiet w μ k → Quiet v μ k) ∧
      ∀ k, M (atKey v k) ((n:ℝ) • r k) := by
  induction n with
  | zero =>
    refine ⟨[],nil C,by simp [Quiet],fun k => ?_⟩
    simpa [atKey] using h.unit
  | succ n ih =>
    obtain ⟨v,hv,hq,mv⟩ := ih
    refine ⟨v++w,hv.append hw,fun k hk => (hq k hk).append hk,fun k => ?_⟩
    simpa only [Nat.cast_succ,add_smul,one_smul,atKey,List.map_append]
      using h.add (mv k) (hm k)

theorem realize [FiniteDimensional ℝ E] [CompactSpace K] (h : PulseLaw μ M)
    (hc : |μ| < C) {d : K → E} (hd : Continuous d) :
    ∃ w : Plan K, Nice C w ∧ (∀ k, d k = 0 → Quiet w μ k) ∧
      ∀ k, M (atKey w k) (d k) := by
  classical
  obtain ⟨v,hv,hq,hm⟩ := h.all
  have hsmall : ∀ᶠ r : ℝ in 𝓝 0, ∀ a ∈ v, ∀ k, |a.1 (r • d k)| < C := by
    apply (eventually_all_finite (I := {a | a ∈ v}) (by
      simpa only [List.mem_toFinset] using (Set.finite_mem_finset v.toFinset))).mpr
    intro a ha
    apply near_all (p := fun k r => |a.1 (r • d k)| < C)
    · exact isOpen_lt (((hv _ ha).1.comp
        (continuous_snd.smul (hd.comp continuous_fst))).abs) continuous_const
    · intro k; simpa [hq _ ha] using hc
  have hn' := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.eventually hsmall
  obtain ⟨n,hn,hb⟩ := ((eventually_gt_atTop (0:ℕ)).and hn').exists
  let r := fun k => (n:ℝ)⁻¹ • d k
  have hr : Continuous r := continuous_const.smul hd
  have hw : Nice C (bindKey v r) := by
    intro a ha
    obtain ⟨b,hmem,rfl⟩ := List.mem_map.mp ha
    exact ⟨(hv b hmem).1.comp hr,(hv b hmem).2,fun k => (hb _ hmem k).le⟩
  have hw' (k : K) : M (atKey (bindKey v r) k) (r k) := by
    simpa [bindKey,atKey,Function.comp_def] using hm (r k)
  obtain ⟨w,nice,quiet,eff⟩ := h.repeat_plan hw hw' n
  refine ⟨w,nice,?_,fun k => ?_⟩
  · intro k hk
    apply quiet
    intro a ha
    obtain ⟨b,hmem,rfl⟩ := List.mem_map.mp ha
    simpa [r,hk] using hq b hmem
  · simpa only [r,smul_inv_smul₀ (by positivity : (n:ℝ) ≠ 0)] using eff k

end PulseLaw
end FixedInput
