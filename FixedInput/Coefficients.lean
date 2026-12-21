module

public import FixedInput.Expansion

/-! Quadratic coefficients in the translated power. Only the driver,
the velocities and their derivatives occur in the coefficients. -/
@[expose] public section
noncomputable section
open GC GC.Test
namespace FixedInput

variable {m d l : ℕ}
open Glyph

@[fun_prop] theorem reDiff : ContDiff ℝ 1 Complex.re := Complex.reCLM.contDiff
@[fun_prop] theorem imDiff : ContDiff ℝ 1 Complex.im := Complex.imCLM.contDiff

namespace Coefficient

theorem ss : Coefficient (fun z : Signal m d => z.p.s^2) := by
  exact ⟨by unfold Signal.p Vel.s; fun_prop,fun _ => by simp [Signal.p,Vel.s],
    fun _ h => h.snd.snd.snd.fst.scalar.sq⟩

theorem aa : Coefficient (fun z : Signal m d => z.p.a^2) := by
  exact ⟨by unfold Signal.p Vel.a; fun_prop,fun _ => by simp [Signal.p,Vel.a],
    fun _ h => h.snd.snd.snd.snd.fst.scalar.sq⟩

theorem ww : Coefficient (fun z : Signal m d => z.p.w^2) := by
  exact ⟨by unfold Signal.p Vel.w; fun_prop,fun _ => by simp [Signal.p,Vel.w],
    fun _ h => h.snd.snd.snd.snd.snd.snd.scalar.sq⟩

theorem cross : Coefficient (fun z : Signal m d => 2*(z.p.a*z.p.s)) := by
  refine ⟨by unfold Signal.p Vel.s Vel.a; fun_prop,fun _ => by simp [Signal.p,Vel.s],?_⟩
  intro n u h
  apply ZPoly.double
  exact h.snd.snd.snd.snd.fst.scalar.mul h.snd.snd.snd.fst.scalar

theorem sv : Coefficient (fun z : Signal m d => z.p.s * horizontal z.p.v) := by
  refine ⟨by unfold Signal.p Vel.s Vel.v horizontal; fun_prop,
    fun _ => by simp [Signal.p,Vel.s],?_⟩
  intro n u h
  apply Poly.mul (j := 1) h.snd.snd.snd.fst.scalar
  unfold horizontal
  exact ZPoly.sum fun i => (h.snd.snd.snd.snd.snd.fst.atIndex i).fst.scalar

theorem vv : Coefficient (fun z : Signal m d => 4 * square z.p.v) := by
  refine ⟨by unfold Signal.p Vel.v square; fun_prop,
    fun _ => by simp [Signal.p,Vel.v,square],?_⟩
  intro n u h
  have hs : ZPoly n 2 (fun t => square (u t).p.v) := by
    unfold square
    apply ZPoly.sum
    intro i
    have hi := h.snd.snd.snd.snd.snd.fst.atIndex i
    exact hi.fst.scalar.sq.add hi.snd.scalar.sq
  simpa using hs.times 4

theorem isp : Coefficient (fun z : Signal m d => (z.q 0).im * z.p.s) := by
  exact ⟨by unfold Signal.q Signal.p Vel.s; fun_prop,fun _ => by simp [Signal.p,Vel.s],
    fun _ h => (h.fst.atIndex 0).im.mul h.snd.snd.snd.fst.scalar⟩

theorem rb : Coefficient (fun z : Signal m d => (z.q 0).re * z.p.b) := by
  exact ⟨by unfold Signal.q Signal.p Vel.b; fun_prop,fun _ => by simp [Signal.p,Vel.b],
    fun _ h => (h.fst.atIndex 0).re.mul h.snd.snd.fst.snd.snd.scalar⟩

theorem rn : Coefficient (fun z : Signal m d => 2*((z.q 0).re * z.nu.s)) := by
  refine ⟨by unfold Signal.q Signal.nu Vel.s; fun_prop,
    fun _ => by simp [Signal.nu,Vel.s],?_⟩
  intro n u h
  apply ZPoly.double
  exact (h.fst.atIndex 0).re.mul h.snd.fst.snd.fst.scalar

theorem ru (i : Axis d) :
    Coefficient (fun z : Signal m d => (z.q 0).re * z.p.u i) := by
  exact ⟨by unfold Signal.q Signal.p Vel.u; fun_prop,
    fun _ => by simp [Signal.p,Vel.u],
    fun _ h => (h.fst.atIndex 0).re.mul (h.snd.snd.fst.fst.atIndex i).scalar⟩

end Coefficient
open Coefficient

variable (T : Table d l)

theorem expand_penalty :
    Expanded (fun (z : Signal m d) X => z.p.a^2 *
      ((Fintype.card (Axis d):ℝ) + penalty T X.1 X.2.1)) := by
  have h1 := Expanded.constant
    ((aa (m := m) (d := d)).scale (Fintype.card (Axis d)))
  have h2 := Expanded.square (aa (m := m)) (Short.window (d := d))
  have h3 : Expanded (fun (z : Signal m d) X =>
      ∑ j, z.p.a^2 * form T.A j (main X.1) (main X.1) ^ 2) := by
    apply Expanded.sum
    exact fun j => Expanded.square aa (Short.eqn T j)
  have h4 := Expanded.square (aa (m := m)) (Short.mismatch_eq T)
  convert h1.add ((h2.add h3).add h4) using 1
  funext z X
  simp only [penalty,vars,Finset.mul_sum,mul_add,Int.cast_natCast]
  ring

theorem expand_power :
    Expanded (fun (z : Signal m d) X => power T X z.p) := by
  have h1 := Expanded.simple (ss (m := m)) (((Short.linear (ix (some T.cost))).add
    Short.one).add (Short.square Glyph.level))
  have h2 := ((Expanded.constant (aa (m := m) (d := d))).sub
    (Expanded.simple cross (Short.one.add Short.norm))).add
      (Expanded.square ss (Short.one.add Short.norm))
  have h3 := Expanded.constant (ww (m := m) (d := d))
  have h4 := expand_penalty (m := m) T
  have h5 := Expanded.constant (sv (m := m) (d := d))
  have h6 := Expanded.simple (vv (m := m) (d := d)) Short.norm
  convert (((((Expanded.zero.sub h1).sub h2).sub h3).sub h4).sub h5).sub h6 using 1
  funext z X
  simp only [power,vars,value,main]
  ring

def coeffRate (z : Signal m d) (X : Base d) :=
  2*z.p.s*z.nu.s*main X.1 T.gain + z.p.s^2*z.p.u (some T.gain)

def translated (z : Signal m d) (X : Base d) :=
  power T X z.p + (z.q 0).im * coeff T X z.p -
    (z.q 0).re * (z.p.b * coeff T X z.p + coeffRate T z X)

theorem expand_translated : Expanded (translated (m := m) T) := by
  let i : Axis d := some T.gain
  have h1 := Expanded.simple (isp (m := m)) (Short.atom speed (ix i))
  have h2 := Expanded.prod (rb (m := m)) (Short.square speed) (Short.linear (ix i))
  have h3 := Expanded.simple (rn (m := m)) (Short.atom speed (ix i))
  have h4 := Expanded.simple (ru (m := m) i) (Short.square speed)
  convert ((expand_power T).add h1).sub (h2.add (h3.add h4)) using 1
  funext z X
  simp only [translated,coeff,coeffRate,vars,value,main,i]
  ring

/-- A single fixed expansion for all values of the prime. -/
structure Expansion (m : ℕ) (T : Table d l) where
  part : Slot d → Signal m d → ℝ
  quality : ∀ i, Coefficient (part i)
  identity : ∀ z X, translated T z X = ∑ i, part i z * term i (vars z X)

def expansion (m : ℕ) (T : Table d l) : Expansion m T where
  part := (expand_translated (m := m) T).choose
  quality := (expand_translated (m := m) T).choose_spec.1
  identity := (expand_translated (m := m) T).choose_spec.2

end FixedInput
