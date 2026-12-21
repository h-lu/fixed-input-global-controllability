module

public import FixedInput.Ceiling
public import FixedInput.Semantics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Equations (3.5) and (3.6). The last coordinate of `Core` is V.
Before the change of height we use the same product with H in that slot. -/
@[expose] public section
noncomputable section
open GC GC.Test Real Finset
namespace FixedInput
variable {d l : ℕ}

abbrev Base (d : ℕ) := Pos d × ℝ × ℝ
abbrev Aux (d : ℕ) := ℝ × ℝ × Planes d × ℝ
abbrev Vel (d : ℕ) := Base d × Aux d
abbrev Core (d : ℕ) := Base d × Planes d × ℝ

abbrev Vel.u (p : Vel d) := p.1.1
abbrev Vel.t (p : Vel d) := p.1.2.1
abbrev Vel.b (p : Vel d) := p.1.2.2
abbrev Vel.s (p : Vel d) := p.2.1
abbrev Vel.a (p : Vel d) := p.2.2.1
abbrev Vel.v (p : Vel d) := p.2.2.2.1
abbrev Vel.w (p : Vel d) := p.2.2.2.2

def baseRate (p : Vel d) : Base d := (p.u,p.t,p.b-p.s^2)

def planeRate (κ : ℝ) (p : Vel d) (z : Planes d) : Planes d :=
  fun i => (-p.b*(z i).1 - p.u i*(z i).2 + p.a^2 + p.s*(p.v i).1,
    -p.b*(z i).2 + (freq κ i)^2*p.u i*(z i).1 + p.s*(p.v i).2)

def power (T : Table d l) (X : Base d) (p : Vel d) :=
  -p.s^2*(main X.1 T.cost + 1 + X.2.2^2) - (p.a-p.s*(1+norm2 X.1))^2 - p.w^2 -
    p.a^2*((Fintype.card (Axis d):ℝ) + penalty T X.1 X.2.1) -
    p.s * horizontal p.v - 4 * norm2 X.1 * square p.v

def coeff (T : Table d l) (X : Base d) (p : Vel d) := p.s^2*main X.1 T.gain

def rhs (T : Table d l) (κ : ℝ) (X : Base d) (p : Vel d) (U : ℝ) :=
  force T κ X.1 X.2.1 X.2.2 p.s p.a p.v p.w U

def core (T : Table d l) (κ U : ℝ) (p : Vel d) (Z : Core d) : Core d :=
  (baseRate p,planeRate κ p Z.2.1,-p.s^2*Z.2.2 + exp Z.1.2.2 * rhs T κ Z.1 p U)

def height (κ : ℝ) (X : Base d) (z : Planes d) (H : ℝ) :=
  exp X.2.2 * (H + pairing κ X.1 z)

theorem rest_core (T : Table d l) (κ U : ℝ) (Z : Core d) : core T κ U 0 Z = 0 := by
  have h : planeRate κ (0 : Vel d) Z.2.1 = 0 := by
    ext i <;> simp [planeRate, Vel.b, Vel.u, Vel.a, Vel.s]
  simp [core,h,baseRate,Vel.u,Vel.t,Vel.b,Vel.s,rhs,force,leak,square,
    Vel.v,Vel.a,Vel.w]

/-- Cancellation of the two angular velocity terms for J = [[0,-1],[κ²,0]]. -/
theorem rotate_deriv {κ : ℝ} (hk : 1 ≤ κ) {x z w : ℝ → ℝ}
    {t u b A B : ℝ} (hx : HasDerivAt x u t)
    (hz : HasDerivAt z (-b*z t-u*w t+A) t)
    (hw : HasDerivAt w (-b*w t+κ^2*u*z t+B) t) :
    HasDerivAt (fun s => z s * cos (κ*x s) + w s * (sin (κ*x s)/κ))
      (-b*(z t*cos (κ*x t) + w t*(sin (κ*x t)/κ)) +
        A*cos (κ*x t) + B*(sin (κ*x t)/κ)) t := by
  have hκ : κ ≠ 0 := by linarith
  convert (hz.mul (hx.const_mul κ).cos).add (hw.mul ((hx.const_mul κ).sin.div_const κ)) using 1
  field_simp
  ring

theorem pairing_deriv {κ : ℝ} (hk : 1 ≤ κ) {x : ℝ → Pos d} {z : ℝ → Planes d}
    {p : Vel d} {t : ℝ} (hx : HasDerivAt x p.u t)
    (hz : HasDerivAt z (planeRate κ p (z t)) t) :
    HasDerivAt (fun s => pairing κ (x s) (z s))
      (-p.b*pairing κ (x t) (z t) + p.a^2*(∑ i, (θ κ (x t) i).1) +
        p.s*pairing κ (x t) p.v) t := by
  have hv (i : Axis d) :
      HasDerivAt (fun s => (z s i).1*(θ κ (x s) i).1 + (z s i).2*(θ κ (x s) i).2)
        (-p.b*((z t i).1*(θ κ (x t) i).1+(z t i).2*(θ κ (x t) i).2) +
          p.a^2*(θ κ (x t) i).1 +
          p.s*((p.v i).1*(θ κ (x t) i).1 + (p.v i).2*(θ κ (x t) i).2)) t := by
    have hzi := hasDerivAt_pi.mp hz i
    have h1 := hasDerivWithinAt_univ.mp (deriv_fst (hasDerivWithinAt_univ.mpr hzi))
    have h2 := hasDerivWithinAt_univ.mp (deriv_snd (hasDerivWithinAt_univ.mpr hzi))
    have h := rotate_deriv (freq_bound hk i).1 (hasDerivAt_pi.mp hx i)
      (z := fun s => (z s i).1) (w := fun s => (z s i).2)
      (b := p.b) (A := p.a^2+p.s*(p.v i).1) (B := p.s*(p.v i).2) (by
        simpa only [planeRate,add_assoc] using h1) h2
    convert h using 1
    all_goals simp only [θ]
    ring
  simpa only [pairing,sum_add_distrib,← mul_sum] using HasDerivAt.fun_sum (fun i _ => hv i)

theorem power_identity (T : Table d l) (κ U : ℝ) (X : Base d) (p : Vel d) :
    power T X p + coeff T X p*U + p.a^2*(∑ i, (θ κ X.1 i).1) +
      p.s * pairing κ X.1 p.v = rhs T κ X p U := by
  simp only [power,coeff,rhs,force,drive,gap,leak,sum_sub_distrib,sum_const,
    card_univ,nsmul_eq_mul,mul_one]
  ring

theorem height_deriv {T : Table d l} {κ U : ℝ} (hk : 1 ≤ κ)
    {X : ℝ → Base d} {z : ℝ → Planes d} {H : ℝ → ℝ} {p : Vel d} {t : ℝ}
    (hx : HasDerivAt X (baseRate p) t)
    (hz : HasDerivAt z (planeRate κ p (z t)) t)
    (hh : HasDerivAt H (-p.b * H t + power T (X t) p + coeff T (X t) p * U) t) :
    HasDerivAt (fun s => height κ (X s) (z s) (H s))
      (-p.s^2 * height κ (X t) (z t) (H t) + exp (X t).2.2 * rhs T κ (X t) p U) t := by
  have hr := hasDerivWithinAt_univ.mp
    (deriv_snd (deriv_snd (hasDerivWithinAt_univ.mpr hx)))
  have hx1 := hasDerivWithinAt_univ.mp (deriv_fst (hasDerivWithinAt_univ.mpr hx))
  have hm := pairing_deriv hk (p := p) hx1 hz
  convert hr.exp.mul (hh.add hm) using 1
  · rfl
  rw [← power_identity]
  simp only [height,baseRate,Pi.add_apply]
  ring

end FixedInput
