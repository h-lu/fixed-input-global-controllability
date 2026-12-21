module

public import FixedInput.Gain

/-! Transport with V fixed, including the inverse needed at the target. -/
@[expose] public section
noncomputable section
open GC Real
namespace FixedInput
variable {d l : ℕ}

def spin (ω a : ℝ) (z : ℝ × ℝ) :=
  (cos (ω*a)*z.1 - sin (ω*a)/ω*z.2, ω*sin (ω*a)*z.1 + cos (ω*a)*z.2)

def swing (κ : ℝ) (B : Base d) (z : Planes d) : Planes d :=
  fun i => exp (-B.2.2) • spin (freq κ i) (B.1 i) (z i)

def travel (κ : ℝ) (B : Base d) (Z : Core d) : Core d :=
  (Z.1+B,swing κ B Z.2.1,Z.2.2)

theorem spin_cancel {ω : ℝ} (h : 1 ≤ ω) (a r : ℝ) (z : ℝ × ℝ) :
    exp (-r) • spin ω a (exp r • spin ω (-a) z) = z := by
  have hw : ω ≠ 0 := by linarith
  have hr := exp_ne_zero r
  apply Prod.ext <;>
    simp only [spin,mul_neg,cos_neg,sin_neg,Prod.smul_mk,smul_eq_mul,exp_neg] <;>
    field_simp
  · nlinarith [congrArg (fun x => z.1*x) (sin_sq_add_cos_sq (ω*a))]
  · nlinarith [congrArg (fun x => z.2*x) (sin_sq_add_cos_sq (ω*a))]

theorem swing_cancel {κ : ℝ} (hk : 1 ≤ κ) (B : Base d) (z : Planes d) :
    swing κ B (swing κ (-B) z) = z := by
  funext i
  simpa only [swing,Prod.snd_neg,Prod.fst_neg,Pi.neg_apply,neg_neg] using
    spin_cancel (freq_bound hk i).1 (B.1 i) B.2.2 (z i)

theorem travel_cont (κ : ℝ) :
    Continuous (fun z : Base d × Core d => travel κ z.1 z.2) := by
  unfold travel swing spin
  fun_prop

theorem swing_cont (κ : ℝ) :
    Continuous (fun z : Base d × Planes d => swing κ z.1 z.2) := by
  unfold swing spin
  fun_prop

theorem spin_flow {ω : ℝ} (h : 1 ≤ ω) (a b : ℝ) (z : ℝ × ℝ) (t : ℝ) :
    let f := fun t : ℝ => exp (-(t*b)) • spin ω (t*a) z
    HasDerivAt f (-b*(f t).1 - a*(f t).2, -b*(f t).2 + ω^2*a*(f t).1) t := by
  have hw : ω ≠ 0 := by linarith
  have ht := ((hasDerivAt_id' t).mul_const a).const_mul ω
  have he := ((hasDerivAt_id' t).mul_const b).neg.exp
  have h₁ := he.mul ((ht.cos.mul_const z.1).sub ((ht.sin.div_const ω).mul_const z.2))
  have h₂ := he.mul (((ht.sin.const_mul ω).mul_const z.1).add (ht.cos.mul_const z.2))
  dsimp only [spin,Prod.smul_mk,smul_eq_mul]
  convert h₁.prodMk h₂ using 1
  apply Prod.ext <;> simp only [Pi.sub_apply,Pi.add_apply,Pi.neg_apply] <;>
    field_simp <;> ring

theorem travel_flow (T : Table d l) {κ : ℝ} (hk : 1 ≤ κ) (μ : ℝ)
    (B : Base d) (Z : Core d) :
    Segment (core T κ μ (B,0)) Z 1 (travel κ B Z) := by
  refine ⟨zero_le_one,fun t => travel κ (t • B) Z,?_,by simp,?_⟩
  · have h : swing κ 0 Z.2.1 = Z.2.1 := by
      ext i <;> simp [swing,spin]
    simp [travel,h]
  intro t _
  apply HasDerivAt.hasDerivWithinAt
  have h₁ : HasDerivAt (fun t : ℝ => Z.1+t • B) B t := by
    simpa using (((hasDerivAt_id' t).smul_const B).const_add Z.1)
  have h₂ : HasDerivAt (fun t : ℝ => swing κ (t • B) Z.2.1)
      (planeRate κ (B,0) (swing κ (t • B) Z.2.1)) t := by
    apply hasDerivAt_pi.mpr
    intro i
    simpa [planeRate,Vel.u,Vel.b,Vel.s,Vel.a,swing] using
      spin_flow (freq_bound hk i).1 (B.1 i) B.2.2 (Z.2.1 i) t
  have hz (X : Base d) : rhs T κ X (B,0) μ = 0 := by
    simp [rhs,force,leak,square,Vel.s,Vel.a,Vel.v,Vel.w]
  simpa [core,travel,baseRate,Vel.u,Vel.t,Vel.b,Vel.s,hz] using
    h₁.prodMk (h₂.prodMk (hasDerivAt_const t Z.2.2))

theorem slow_travel (T : Table d l) {κ ε : ℝ} (hk : 1 ≤ κ) (he : 0 < ε)
    (μ : ℝ) (B : Base d) (Z : Core d) :
    Segment (core T κ μ (ε • B,0)) Z (1*ε⁻¹) (travel κ B Z) := by
  apply Segment.unscale (inv_pos.mpr he)
  have eq : (fun Y => ε⁻¹ • core T κ μ (ε • B,0) Y) = core T κ μ (B,0) := by
    funext Y
    have hz (A : Base d) : rhs T κ Y.1 (A,0) μ = 0 := by
      simp [rhs,force,leak,square,Vel.s,Vel.a,Vel.v,Vel.w]
    have hp : ε⁻¹ • planeRate κ (ε • B,0) Y.2.1 = planeRate κ (B,0) Y.2.1 := by
      ext i <;> simp [planeRate,Vel.b,Vel.u,Vel.s,Vel.a] <;> field_simp
    simp [core,Prod.smul_mk,baseRate,Vel.u,Vel.b,Vel.t,Vel.s,hp,hz,he.ne']
  rw [eq]
  exact travel_flow T hk μ B Z

end FixedInput
