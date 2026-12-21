module

public import FixedInput.GlobalODE

/-! Appending an affine block preserves global solvability.
An arbitrary continuous translation is allowed in the argument of the
drift. This will absorb the primitive of the measurable input. -/
@[expose] public section
noncomputable section
open GC FixedInput.GlobalODE
namespace FixedInput

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def Tower (f : E → E) : Prop :=
  ∀ (b : ℝ → E), Continuous b → ∀ (a : ℝ) (p : E),
    ∃! x, IVP (fun t y => f (y+b t)) a p x

def AffineBlock (g : E × F → F) : Prop :=
  ∀ (p : E) (x y : F) (t : ℝ),
    g (p,t • (x-y)) = g (p,0) + t • (g (p,x) - g (p,y))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem AffineBlock.of_const (g : E → F) :
    AffineBlock (fun z => g z.1) := by intro p x y t; simp

theorem AffineBlock.bound {g : E × F → F} (hg : ContDiff ℝ 1 g) (ha : AffineBlock g)
    (p : E) (x y : F) :
    ‖g (p,x) - g (p,y)‖ ≤ ‖fderiv ℝ g (p,0)‖ * ‖x-y‖ := by
  let z := fun t : ℝ => (p,t • (x-y))
  have hz : HasDerivAt z (0,x-y) 0 := by
    simpa only [one_smul] using (hasDerivAt_const (0 : ℝ) p).prodMk
      ((hasDerivAt_id' (0 : ℝ)).smul_const (x-y))
  have h := ((hg.differentiable (by simp) (z 0)).hasFDerivAt.comp_hasDerivAt 0 hz)
  have he : g ∘ z = fun t : ℝ => g (p,0) + t • (g (p,x) - g (p,y)) :=
    funext (ha p x y)
  rw [he,show z 0 = (p,0) by simp [z]] at h
  have hd := h.unique (((hasDerivAt_id' (0 : ℝ)).smul_const
    (g (p,x) - g (p,y))).const_add (g (p,0)))
  rw [one_smul] at hd
  simpa only [hd,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] using
    (fderiv ℝ g (p,0)).le_opNorm (0,x-y)

theorem AffineBlock.solve [CompleteSpace F] {g : E × F → F}
    (hg : ContDiff ℝ 1 g) (ha : AffineBlock g)
    {c : ℝ → E} {b : ℝ → F} (hc : Continuous c) (hb : Continuous b)
    (a : ℝ) (p : F) :
    ∃! y, IVP (fun t x => g (c t,x+b t)) a p y := by
  let k := fun t => ‖fderiv ℝ g (c t,0)‖ + ‖g (c t,0+b t)‖
  have hk : Continuous k := ((hg.continuous_fderiv one_ne_zero).comp
    (hc.prodMk continuous_const)).norm.add
      (hg.continuous.comp (hc.prodMk (continuous_const.add hb))).norm
  apply GlobalODE.solve (f := fun t x => g (c t,x+b t)) (hg.continuous.comp
    ((hc.comp continuous_fst).prodMk (continuous_snd.add (hb.comp continuous_fst)))) hk
  · intro t; exact le_add_of_nonneg_left (norm_nonneg _)
  · intro t x y
    have h := ha.bound hg (c t) (x+b t) (y+b t)
    rw [add_sub_add_right_eq_sub] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (norm_nonneg _)) (norm_nonneg _))

theorem Tower.linear [CompleteSpace E] (A : E →L[ℝ] E) : Tower A := by
  intro b hb a p
  apply AffineBlock.solve (g := fun z : ℝ × E => A z.2)
    (A.contDiff.comp contDiff_snd) _ (continuous_const (y := (0 : ℝ))) hb
  intro _ x y t
  simp

theorem Tower.append [CompleteSpace F] {f : E → E} (hf : Tower f)
    {g : E × F → F} (hg : ContDiff ℝ 1 g) (ha : AffineBlock g) :
    Tower (fun z => (f z.1,g z)) := by
  intro b hb a p
  obtain ⟨x,hx,ux⟩ := hf _ hb.fst a p.1
  have hc : Continuous x := continuous_iff_continuousAt.mpr fun t =>
    (hx.2 t).continuousAt
  obtain ⟨y,hy,uy⟩ := ha.solve hg (hc.add hb.fst) hb.snd a p.2
  refine ⟨fun t => (x t,y t),⟨Prod.ext hx.1 hy.1, fun t =>
    (hx.2 t).prodMk (hy.2 t)⟩,?_⟩
  intro z hz
  have he : (fun t => (z t).1) = x := ux _ ⟨congrArg Prod.fst hz.1,fun t =>
    hasDerivWithinAt_univ.mp (deriv_fst (hasDerivWithinAt_univ.mpr (hz.2 t)))⟩
  have he' : (fun t => (z t).2) = y := by
    subst x
    exact uy _ ⟨congrArg Prod.snd hz.1,fun t =>
      hasDerivWithinAt_univ.mp (deriv_snd (hasDerivWithinAt_univ.mpr (hz.2 t)))⟩
  exact funext fun t => Prod.ext (congrFun he t) (congrFun he' t)

theorem Tower.integrate [CompleteSpace F] {f : E → E} (hf : Tower f)
    {g : E → F} (hg : ContDiff ℝ 1 g) :
    Tower (fun z : E × F => (f z.1,g z.1)) :=
  hf.append (hg.comp contDiff_fst) (AffineBlock.of_const g)

theorem Tower.transport {f : E → E} (hf : Tower f) (e : E ≃L[ℝ] F) :
    Tower (fun z => e (f (e.symm z))) := by
  intro b hb a p
  obtain ⟨x,hx,huniq⟩ := hf _ (e.symm.continuous.comp hb) a (e.symm p)
  refine ⟨e ∘ x,⟨by simp [hx.1],fun t => ?_⟩,?_⟩
  · simpa [map_add] using
      e.hasFDerivAt.comp_hasDerivAt t (hx.2 t)
  intro y hy
  have he : e.symm ∘ y = x := by
    apply huniq
    refine ⟨congrArg e.symm hy.1,fun t => ?_⟩
    simpa [map_add] using
      e.symm.hasFDerivAt.comp_hasDerivAt t (hy.2 t)
  rw [← he]
  simp [Function.comp_def]

end FixedInput
