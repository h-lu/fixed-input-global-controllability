module

public import FixedInput.Height

/-! The physical and height coordinates are globally equivalent.
Consequences include the obstruction for arbitrary interval solutions
and the uniform relaxed transfer on the physical state. -/
@[expose] public section
noncomputable section
open GC Real
namespace FixedInput

set_option maxRecDepth 4000

variable {m d l : ℕ} (T : Table d l) (κ : ℝ)

def restore (y : World m d (Register d)) : Body m d :=
  ((((y.1,y.2.1.1),y.2.1.2.1),y.2.2),
    exp (-y.2.1.1.2.2) * y.2.1.2.2 - pairing κ y.2.1.1.1 y.2.1.2.1 -
      readH T (sample y.1) y.2.1.1 y.2.2 0)

theorem readH_add (z : Signal m d) (X : Base d) (ρ : Register d) (h : ℝ) :
    readH T z X ρ h = h + readH T z X ρ 0 := by
  simp only [readH,linearHeight,zero_add,add_assoc]

theorem restore_lift (x : Body m d) : restore T κ (liftBody T κ x) = x := by
  refine Prod.ext rfl ?_
  change exp (-x.base.2.2)*readV T κ x - pairing κ x.base.1 x.planes -
    readH T (sample x.front) x.base x.rho 0 = x.2
  rw [readV,height,readH_add T _ _ _ x.2,← mul_assoc,exp_neg,inv_mul_cancel₀
    (exp_ne_zero _),one_mul,add_sub_cancel_right,add_sub_cancel_right]

theorem lift_restore (y : World m d (Register d)) : liftBody T κ (restore T κ y) = y := by
  refine Prod.ext rfl (Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl)
  change readV T κ (restore T κ y) = y.2.1.2.2
  rw [readV,height,readH_add]
  simp only [Body.base,Body.front,Body.planes,Body.rho,restore,sub_add_cancel]
  rw [← mul_assoc,exp_neg,mul_inv_cancel₀ (exp_ne_zero _),one_mul]

theorem readH_diff : ContDiff ℝ 1 (fun z : Signal m d × Base d × Register d × ℝ =>
    readH T z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold readH linearHeight
  apply ContDiff.add
  · apply ContDiff.add (by fun_prop)
    apply ContDiff.sum
    intro i _
    apply ContDiff.mul (by fun_prop)
    exact (term_diff i).comp (contDiff_snd.fst.prodMk contDiff_fst.snd.snd.snd.fst)
  · unfold coeff Signal.p Signal.q Vel.s main
    fun_prop

theorem pairing_diff (d : ℕ) (κ : ℝ) :
    ContDiff ℝ 1 (fun z : Pos d × Planes d => pairing κ z.1 z.2) := by
  unfold pairing θ
  fun_prop

theorem readV_diff : ContDiff ℝ 1 (@readV m d l T κ) := by
  unfold readV height
  apply ContDiff.mul (by unfold Body.base; fun_prop)
  apply ContDiff.add
  · let f := fun x : Body m d => (sample x.front,x.base,x.rho,x.2)
    have hf : ContDiff ℝ 1 f := by unfold f sample Body.front Body.base Body.rho; fun_prop
    have h := (readH_diff T).comp hf
    simp only [Function.comp_def,f] at h
    exact h
  · exact (pairing_diff d κ).comp (contDiff_fst.fst.fst.snd.fst.prodMk contDiff_fst.fst.snd)

theorem restore_cont : Continuous (@restore m d l T κ) := by
  let a := fun y : World m d (Register d) => (sample y.1,y.2.1.1,y.2.2,(0:ℝ))
  have ha : Continuous a := by unfold a sample; fun_prop
  have h := (readH_diff T).continuous.comp ha
  simp only [a,Function.comp_def] at h
  have hp : Continuous (fun y : World m d (Register d) =>
      pairing κ y.2.1.1.1 y.2.1.2.1) :=
    (pairing_diff d κ).continuous.comp
      (continuous_snd.fst.fst.fst.prodMk continuous_snd.fst.snd.fst)
  unfold restore
  exact (by fun_prop : Continuous (fun y : World m d (Register d) =>
    (((y.1,y.2.1.1),y.2.1.2.1),y.2.2))).prodMk
    (((continuous_snd.fst.fst.snd.snd.neg.rexp.mul continuous_snd.fst.snd.snd).sub hp).sub h)

def coords (m : ℕ) : Body m d ≃ₜ World m d (Register d) where
  toFun := liftBody T κ
  invFun := restore T κ
  left_inv := restore_lift T κ
  right_inv := lift_restore T κ
  continuous_toFun := by
    have h := (readV_diff (m := m) T κ).continuous
    exact continuous_fst.fst.fst.fst.prodMk
      ((continuous_fst.fst.fst.snd.prodMk (continuous_fst.fst.snd.prodMk h)).prodMk
        continuous_fst.snd)
  continuous_invFun := restore_cont T κ

theorem readV_zero : readV T κ (0 : Body m d) = 0 := by
  simp [readV,height,Body.front,Body.base,Body.planes,Body.rho,readH,linearHeight,
    sample,Signal.q,pairing]

theorem readV_onto : Function.Surjective (@readV m d l T κ) := by
  intro t
  obtain ⟨x,hx⟩ := (coords T κ m).surjective (0,(0,0,t),0)
  exact ⟨x,congrArg (fun z => z.2.1.2.2) hx⟩

variable {T κ} (e : Acc d ≃L[ℝ] Vec m) (A : Expansion m T)

theorem physical_world (hk : 1 ≤ κ) :
    Regular (world e T κ (extra A)) ∧
    Respects (physical e A κ) (world e T κ (extra A)) (coords T κ m) :=
  projected_regular («π» := liftBody T κ) (physical_regular e A κ) (world_diff e T κ (extra_diff A))
    (coords T κ m).surjective (lift_deriv e A hk)

theorem physical_uniform {a : ℕ} {C : ℝ} (hg : Good a C) :
    Uniformly (physical e A (prime a)) C := by
  obtain ⟨h,hs⟩ := physical_world e A (prime_ge a)
  exact Uniformly.map (world_uniform h (extra_free A) hg)
    (Respects.inverse («π» := coords T (prime a) m) hs)
    (coords T (prime a) m).symm.continuous _ (coords T (prime a) m).continuous
    (coords T (prime a) m).left_inv

theorem readV_rate (hk : 1 ≤ κ) (x : Body m d) (u : ℝ) :
    fderiv ℝ (readV T κ) x (physical e A κ u x) =
      (core T κ u x.front.2 (x.base,0,readV T κ x)).2.2 := by
  have hf := physical_regular e A κ
  have hd := hf.deriv u x 0
  have hv := ((readV_diff T κ).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hd
  have hv' := sndD (sndD (fstD (sndD (lift_deriv e A hk u _ 0 hd))))
  rw [hf.zero] at hv hv'
  exact hv.unique hv'

theorem physical_obstruction {a : ℕ} {C : ℝ} (hc : 0 ≤ C) (h : ¬Good a C) :
    Obstruction (physical e A (prime a)) C :=
  core_obstruction T hc h _ (readV T (prime a)) (readV_diff T _) (readV_zero T _)
    (readV_onto T _) (fun x u => ⟨_,_,readV_rate e A (prime_ge a) x u⟩)

end FixedInput
