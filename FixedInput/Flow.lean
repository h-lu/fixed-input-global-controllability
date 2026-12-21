module

public import FixedInput.Complete
public import Bridge.AnalyticFlow

/-! Two-sided flows for constant amplitudes. Negative time is used
only for taking preimages. Duration zero is allowed in intermediate
continuous families and is removed when forming an admissible word. -/
@[expose] public section
noncomputable section
open GC Set Filter Topology
namespace FixedInput

variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

structure Regular (f : ℝ → E → E) : Prop where
  smooth : ContDiff ℝ 1 (Function.uncurry f)
  exists_curve : ∀ u p, ∃ x : ℝ → E, x 0 = p ∧ ∀ t, HasDerivAt x (f u (x t)) t

variable {f : ℝ → E → E}

theorem Tower.regular {g : E → E} (hg : Tower g) (hc : ContDiff ℝ 1 g) (w : E) :
    Regular (fun u x => g x + u • w) := by
  refine ⟨(hc.comp contDiff_snd).add (contDiff_fst.smul contDiff_const),?_⟩
  intro u p
  obtain ⟨x,hx,_⟩ := hg (fun t => t • u • w) (by fun_prop) 0 p
  refine ⟨fun t => x t + t • u • w, by simp [hx.1],fun t => ?_⟩
  simpa only [one_smul] using (hx.2 t).fun_add ((hasDerivAt_id' t).smul_const (u • w))

/-- Classical choice of the global integral curve. All uses carry
a proof of regularity and uniqueness is proved below. -/
def path (f : ℝ → E → E) (u : ℝ) (p : E) : ℝ → E :=
  Classical.epsilon (fun x : ℝ → E => x 0 = p ∧ ∀ t, HasDerivAt x (f u (x t)) t)

def go (f : ℝ → E → E) (u t : ℝ) (p : E) := path f u p t

theorem Regular.fixed (hf : Regular f) (u : ℝ) : ContDiff ℝ 1 (f u) :=
  hf.smooth.comp (contDiff_const.prodMk contDiff_id)

theorem Regular.zero (hf : Regular f) (u : ℝ) (p : E) : go f u 0 p = p :=
  (Classical.epsilon_spec (hf.exists_curve u p)).1

theorem Regular.deriv (hf : Regular f) (u : ℝ) (p : E) (t : ℝ) :
    HasDerivAt (fun s => go f u s p) (f u (go f u t p)) t :=
  (Classical.epsilon_spec (hf.exists_curve u p)).2 t

theorem Regular.segment (hf : Regular f) (u : ℝ) {t : ℝ} (ht : 0 ≤ t) (p : E) :
    Segment (f u) p t (go f u t p) :=
  ⟨ht,_,hf.zero u p,rfl,fun s _ => (hf.deriv u p s).hasDerivWithinAt⟩

theorem signed_segment {g : E → E} {x : ℝ → E} (h : ∀ t, HasDerivAt x (g (x t)) t)
    (t : ℝ) : Segment (fun z => t • g z) (x 0) 1 (x t) := by
  refine ⟨zero_le_one,fun s => x (s*t),by simp,by simp,?_⟩
  intro s _
  simpa only [Function.comp_def,one_mul] using
    ((h _).scomp s ((hasDerivAt_id' s).mul_const t)).hasDerivWithinAt

def frozen (f : ℝ → E → E) (z : (ℝ × ℝ) × E) :=
  ((0 : ℝ × ℝ),z.1.2 • f z.1.1 z.2)

theorem Regular.frozen_segment (hf : Regular f) (z : (ℝ × ℝ) × E) :
    Segment (frozen f) z 1 (z.1,go f z.1.1 z.1.2 z.2) := by
  obtain ⟨h,x,h0,h1,hd⟩ := signed_segment (hf.deriv z.1.1 z.2) z.1.2
  rw [hf.zero] at h0
  exact ⟨h,fun s => (z.1,x s),Prod.ext rfl h0,Prod.ext rfl h1,
    fun s hs => (hasDerivWithinAt_const s _ z.1).prodMk (hd s hs)⟩

theorem Regular.frozen_smooth (hf : Regular f) : ContDiff ℝ 1 (frozen f) :=
  contDiff_const.prodMk (contDiff_fst.snd.smul (hf.smooth.comp
    (contDiff_fst.fst.prodMk contDiff_snd)))

variable [FiniteDimensional ℝ E]

theorem Regular.unique (hf : Regular f) (u : ℝ) {x : ℝ → E}
    (h : ∀ t, HasDerivAt x (f u (x t)) t) (t : ℝ) :
    go f u t (x 0) = x t := by
  have h' := signed_segment (hf.deriv u (x 0)) t
  rw [hf.zero] at h'
  exact h'.unique (contDiff_const.smul (hf.fixed u)) (signed_segment h t)

theorem Regular.add (hf : Regular f) (u t s : ℝ) (p : E) :
    go f u (t+s) p = go f u t (go f u s p) := by
  have h := hf.unique u (x := fun a => go f u (a+s) p)
    (fun a => (hf.deriv u p _).comp_add_const a s) t
  simpa using h.symm

theorem Regular.cancel (hf : Regular f) (u t : ℝ) (p : E) :
    go f u t (go f u (-t) p) = p := by rw [← hf.add,add_neg_cancel,hf.zero]

theorem Regular.stationary (hf : Regular f) {u : ℝ} {p : E} (h : f u p = 0) (t : ℝ) :
    go f u t p = p :=
  hf.unique u (x := fun _ => p) (fun s => by rw [h]; exact hasDerivAt_const s p) t

theorem Regular.cont (hf : Regular f) :
    Continuous (fun z : (ℝ × ℝ) × E => go f z.1.1 z.1.2 z.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨φ,hφ,h⟩ := (hf.frozen_segment z).stable hf.frozen_smooth
  apply hφ.snd_nhds.congr'
  filter_upwards [h] with a ha
  exact congrArg Prod.snd (ha.unique hf.frozen_smooth (hf.frozen_segment a))

theorem Regular.apply {K : Type} [TopologicalSpace K] (hf : Regular f)
    {u t : K → ℝ} {x : K → E} (hu : Continuous u) (ht : Continuous t)
    (hx : Continuous x) : Continuous (fun k => go f (u k) (t k) (x k)) :=
  hf.cont.comp ((hu.prodMk ht).prodMk hx)

/-- The analytic path lifting hypothesis comes from the polynomial table.
Freezing time as a coordinate works at zero as well as at either sign. -/
theorem Regular.diff (hf : Regular f) (ha : JointAnalytic f) :
    ContDiff ℝ 1 (fun z : (ℝ × ℝ) × E => go f z.1.1 z.1.2 z.2) := by
  have hG : APaths (frozen f) :=
    (APaths.const _).pair ((APaths.snd.comp APaths.fst).smul
      (APaths.comp ha (APaths.snd.pair (APaths.fst.comp APaths.fst))))
  rw [contDiff_iff_contDiffAt]
  intro z
  obtain ⟨φ,hφ,_,h⟩ := (hf.frozen_segment z).astable hG
  apply (hφ.snd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ⊤)).congr_of_eventuallyEq
  filter_upwards [h] with a ha'
  exact congrArg Prod.snd ((hf.frozen_segment a).unique hf.frozen_smooth ha')

theorem Regular.eq_of_segment (hf : Regular f) {u t : ℝ} {x y : E}
    (h : Segment (f u) x t y) : go f u t x = y :=
  (hf.segment u h.1 x).unique (hf.fixed u) h

end FixedInput
