module

public import FixedInput.Rack

/-! Physical block order. The input still acts on all real parts of
the oscillator bank. A final integral shear puts it in one coordinate. -/
@[expose] public section
noncomputable section
open GC
namespace FixedInput

abbrev Carriage (m d : ℕ) := Head m d × Base d
abbrev Stage (m d : ℕ) := Carriage m d × Planes d
abbrev Stack (m d : ℕ) := Stage m d × Register d
abbrev Body (m d : ℕ) := Stack m d × ℝ

variable {m d l : ℕ} {T : Table d l} (e : Acc d ≃L[ℝ] Vec m)
  (A : Expansion m T) (κ : ℝ)

def chassis (z : Carriage m d) :=
  (frameDrift e (first d (Register d)) z.1,baseRate z.1.2)

def turns (z : Stage m d) := planeRate κ z.1.1.2 z.2

def stage (z : Stage m d) := (chassis e z.1,turns κ z)

def shelves (z : Stack m d) := extra A z.1.1.1 z.1.1.2 z.2

def stack (z : Stack m d) := (stage e κ z.1,shelves A z)

def bottom (z : Body m d) :=
  resetRate (sample z.1.1.1.1) z.1.1.1.1.1.2.2 z.2

def drift (z : Body m d) : Body m d := (stack e A κ z.1,bottom z)

def inputLine (m d : ℕ) : Body m d :=
  ((((wire m (Acc d) (Vel d),0),0),0),0)

def physical (u : ℝ) (z : Body m d) := drift e A κ z + u • inputLine m d

theorem physical_eq (u : ℝ) (z : Body m d) :
    physical e A κ u z =
      ((((pilot e u z.1.1.1.1,baseRate z.1.1.1.1.2),turns κ z.1.1),
        shelves A z.1),bottom z) := by
  simp only [physical,drift,stack,stage,chassis,pilot,frame_form,inputLine,
    Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero]

theorem chassis_diff : ContDiff ℝ 1 (chassis e) := by
  apply ContDiff.prodMk ((frame_diff e (first d (Register d))).comp contDiff_fst)
  unfold baseRate Vel.u Vel.t Vel.b Vel.s
  fun_prop

theorem turns_diff : ContDiff ℝ 1 (@turns m d κ) := by
  unfold turns planeRate Vel.u Vel.a Vel.b Vel.s Vel.v
  fun_prop

theorem shelves_diff : ContDiff ℝ 1 (shelves A) := by
  let f := fun z : Stack m d => (z.1.1.1,z.1.1.2,z.2)
  have hf : ContDiff ℝ 1 f := by unfold f; fun_prop
  have h := (extra_diff A).comp hf
  simp only [Function.comp_def,f] at h
  exact h

theorem bottom_diff : ContDiff ℝ 1 (@bottom m d) := by
  unfold bottom resetRate sample Signal.p Vel.b
  fun_prop

theorem drift_diff : ContDiff ℝ 1 (drift e A κ) := by
  have h : ContDiff ℝ 1 (stage e κ) :=
    ((chassis_diff e).comp contDiff_fst).prodMk (turns_diff κ)
  have h' : ContDiff ℝ 1 (stack e A κ) :=
    (h.comp contDiff_fst).prodMk (shelves_diff A)
  exact (h'.comp contDiff_fst).prodMk bottom_diff

theorem turns_affine : AffineBlock (@turns m d κ) := by
  intro p x y t
  ext i <;> simp [turns,planeRate] <;> ring

theorem shelves_affine : AffineBlock (shelves A) := by
  intro p x y t
  funext j
  simp only [shelves,extra,rack,coupling,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,Pi.sub_apply,smul_eq_mul,
    zero_mul,Finset.sum_const_zero,mul_assoc,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

theorem bottom_affine : AffineBlock (@bottom m d) := by
  intro p x y t
  simp only [bottom,resetRate,smul_eq_mul]
  ring

theorem drift_tower : Tower (drift e A κ) := by
  have h0 : ContDiff ℝ 1 (fun z : Head m d => baseRate z.2) := by
    unfold baseRate Vel.u Vel.t Vel.b Vel.s
    fun_prop
  have h1 : Tower (chassis e) := (frame_tower e (first d (Register d))).integrate h0
  have h2 : Tower (stage e κ) := h1.append (turns_diff κ) (turns_affine κ)
  have h3 : Tower (stack e A κ) := h2.append (shelves_diff A) (shelves_affine A)
  exact h3.append bottom_diff bottom_affine

theorem physical_complete : CompleteFlow (physical e A κ) :=
  (drift_tower e A κ).complete (drift_diff e A κ).continuous _

theorem physical_regular : Regular (physical e A κ) :=
  (drift_tower e A κ).regular (drift_diff e A κ) _

theorem drift_zero : drift e A κ 0 = 0 := by
  have hq : observation (0 : Bank m) = 0 := by simpa using observation_bias m 0
  have h1 : frameDrift e (first d (Register d)) 0 = 0 := by
    simp [frameDrift,jetDrift,hq]
  have h2 : planeRate κ (0 : Vel d) 0 = 0 := by
    ext i <;> simp [planeRate,Vel.a,Vel.s]
  have h3 : extra A 0 0 0 = 0 := by
    have h := extra_rest A 0 0 0 0
    have hz : lower ((0,0) : Letters d) 0 = 0 := by funext j; simp [lower]
    simpa [release,hz] using! h
  simp only [drift,stack,stage,chassis,turns,shelves,bottom,resetRate,sample,
    Signal.p,Prod.fst_zero,Prod.snd_zero,h1,h2,h3]
  simp [baseRate,Vel.u,Vel.t,Vel.s,Vel.b]

end FixedInput
