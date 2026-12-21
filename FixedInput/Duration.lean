module

public import FixedInput.Semantics
public import Bridge.FamilyList

/-! Section 2. The countable index includes all the signs. The space on
which Sard's theorem is used consists solely of real durations. -/
@[expose] public section
noncomputable section
open GC GC.Cert Set Filter Function
open scoped Topology ContDiff
namespace FixedInput.Upper

variable {n m k l : ℕ} {F : Vec m → Vec n → Vec n} {p q : Vec n}

def amps (m : ℕ) (s : Bool) : Vec m := fun _ => level 1 s
def two (F : Vec m → Vec n → Vec n) := F ∘ amps m

def fixed (s : Fin k → Bool) (d : Vec k) : Params (Vec m) k :=
  fun i => (amps m (s i), d i)

def atTime (F : Vec m → Vec n → Vec n) (p : Vec n) (s : Fin k → Bool) (d : Vec k) :=
  endpoint F p (fixed s d)

theorem mapRun {w : Word Bool} :
    Run (two F) p w q ↔ Run F p (w.map fun z => (amps m z.1,z.2)) q := by
  induction w generalizing p with
  | nil => simp only [List.map_nil]; constructor <;> intro h <;> cases h <;> exact .nil _
  | cons z w ih =>
    obtain ⟨b,d⟩ := z
    rw [List.map_cons]
    constructor
    · intro h
      obtain ⟨hd,_,hs,hw⟩ := h.split
      exact .cons hd hs (ih.mp hw)
    · intro h
      obtain ⟨hd,_,hs,hw⟩ := h.split
      exact .cons hd hs (ih.mpr hw)

theorem wordForm (h : ∃ w, Run (two F) p w q) :
    ∃ k, ∃ s : Fin k → Bool, ∃ d : Vec k, Run F p (List.ofFn (fixed s d)) q := by
  obtain ⟨w,hw⟩ := h
  refine ⟨w.length,fun i => (w.get i).1,fun i => (w.get i).2,?_⟩
  have he := List.ofFn_comp' w.get (fun z => (amps m z.1,z.2))
  rw [List.ofFn_get] at he
  exact he.symm ▸ mapRun.mp hw

theorem smoothTime (hf : JointAnalytic F) {s : Fin k → Bool} {d : Vec k}
    (h : Run F p (List.ofFn (fixed s d)) q) :
    ContDiffAt ℝ ω (atTime F p s) d ∧
    ∀ᶠ t in 𝓝 d, Run F p (List.ofFn (fixed s t)) (atTime F p s t) :=
  hf.family (x := fun _ => p) (W := fixed s) contDiffAt_const (by unfold fixed; fun_prop) h

theorem fromPoint (hf : JointAnalytic F) (h : Global (two F)) (p : Vec n) :
    ∃ k, ∃ s : Fin k → Bool, ∃ d : Vec k,
      Run F p (List.ofFn (fixed s d)) (atTime F p s d) ∧
      Surjective (fderiv ℝ (atTime F p s) d) := by
  obtain ⟨seq,hseq⟩ := exists_surjective_nat (Σ k, Fin k → Bool)
  let D := fun i => Vec (seq i).1
  let f := fun i => atTime F p (seq i).2
  let S := fun i => {d : D i | Run F p (List.ofFn (fixed (seq i).2 d)) (f i d)}
  have hc : (⋃ i, f i '' S i) ∈ 𝓝 p := by
    apply Eventually.of_forall
    intro y
    obtain ⟨_,_,w,_,hw⟩ := h p y
    obtain ⟨k,s,d,hd⟩ := wordForm (F := F) ⟨_,hw⟩
    have cov (b : Σ k, Fin k → Bool) (d : Vec b.1)
        (hr : Run F p (List.ofFn (fixed b.2 d)) y) :
        y ∈ ⋃ i, f i '' S i := by
      obtain ⟨i,rfl⟩ := hseq b
      have e : f i d = y := hr.finish_eq hf.fixed
      exact mem_iUnion.mpr ⟨i,d,by change Run _ _ _ (f i d); rwa [e],e⟩
    exact cov ⟨k,s⟩ d hd
  obtain ⟨i,d,hr,hs⟩ := regular_point (D := D) S f
    (fun i t ht => (smoothTime (s := (seq i).2) (d := t) hf ht).1) hc
  exact ⟨_,_,d,hr,hs⟩

theorem joinFixed (s : Fin k → Bool) (u : Fin l → Bool) (d : Vec k) (t : Vec l) :
    List.ofFn (fixed (m := m) (Fin.append s u) (Fin.append d t)) =
      List.ofFn (fixed s d) ++ List.ofFn (fixed u t) := by
  rw [List.ofFn_add]
  change List.ofFn (fun i => fixed _ _ (Fin.castAdd l i)) ++ _ = _
  simp [fixed,Fin.append_left,Fin.append_right]
  rfl

/-- Appending a fixed suffix preserves the rank on the prefix durations.
Invertibility is local even when some trajectories escape in finite time. -/
theorem regular (hf : JointAnalytic F) (h : Global (two F)) (p q : Vec n) :
    ∃ k, ∃ s : Fin k → Bool, ∃ d : Vec k,
      Run F p (List.ofFn (fixed s d)) q ∧ Surjective (fderiv ℝ (atTime F p s) d) := by
  obtain ⟨k,s,d,hd,hr⟩ := fromPoint hf h p
  obtain ⟨_,_,w,_,hw⟩ := h (atTime F p s d) q
  obtain ⟨l,u,t,ht⟩ := wordForm (F := F) ⟨_,hw⟩
  let A : Vec k → Vec (k+l) := fun x => Fin.append x t
  let G := atTime F p (Fin.append s u)
  let g := fun y => finish F y (List.ofFn (fixed u t))
  have hj : Run F p (List.ofFn (fixed (Fin.append s u) (A d))) q := by
    unfold A
    rw [joinFixed]
    exact hd.append ht
  refine ⟨_,_,_,hj,?_⟩
  have ha : ContDiffAt ℝ ω A d := by
    apply contDiffAt_pi.mpr
    intro i
    induction i using Fin.addCases with
    | left i => simp only [A, Fin.append_left]; fun_prop
    | right i => simp only [A, Fin.append_right]; exact contDiffAt_const
  obtain ⟨df,rf⟩ := smoothTime hf hd
  obtain ⟨dg,rg⟩ := hf.start ht
  have eq : G ∘ A =ᶠ[𝓝 d] g ∘ atTime F p s := by
    filter_upwards [rf,df.continuousAt.tendsto.eventually rg] with b hb hb'
    change finish F p (List.ofFn (fixed (Fin.append s u) (Fin.append b t))) = _
    rw [joinFixed]
    exact (hb.append hb').finish_eq hf.fixed
  have D := (dg.differentiableAt (by decide)).hasFDerivAt.comp d
    (df.differentiableAt (by decide)).hasFDerivAt
  have H := ((smoothTime hf hj).1.differentiableAt (by decide)).hasFDerivAt.comp d
    (ha.differentiableAt (by decide)).hasFDerivAt
  have e := (D.congr_of_eventuallyEq eq).unique H
  intro y
  obtain ⟨v,hv⟩ := (hf.invertible ht).comp hr y
  exact ⟨fderiv ℝ A d v,(DFunLike.congr_fun e v).symm.trans hv⟩

end FixedInput.Upper
