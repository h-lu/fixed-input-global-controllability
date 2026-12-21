module

public import FixedInput.Rows
public import Mathlib.Tactic.DeriveFintype

/-! Lists of four factors with neutral padding. The coordinates are
ordered positions, so multiplicity in differentiation is automatic.
The constant product also has a free coefficient. -/
@[expose] public section
noncomputable section

namespace GC.ZPoly
variable {n d : ℕ} {f g : Vec n → ℝ}

theorem zero : ZPoly n d (fun _ => (0:ℝ)) := .const ⟨0,by simp⟩
theorem one : ZPoly n d (fun _ => (1:ℝ)) := .const ⟨1,by simp⟩

theorem neg (h : ZPoly n d f) : ZPoly n d (fun x => -f x) := by
  simpa using h.times (-1)

theorem sub (h : ZPoly n d f) (h' : ZPoly n d g) :
    ZPoly n d (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem sum {I : Type} [Fintype I] {v : Vec n → I → ℝ}
    (h : ∀ i, ZPoly n d (fun x => v x i)) : ZPoly n d (fun x => ∑ i, v x i) := by
  classical
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simpa using (zero (n := n) (d := d))
  | @insert i s hi ih => simpa [Finset.sum_insert hi] using (h i).add ih

theorem sq (h : ZPoly n 1 f) : ZPoly n 2 (fun x => f x ^ 2) := by
  simpa only [pow_two] using! h.mul h

theorem double (h : ZPoly n d f) : ZPoly n d (fun x => 2*f x) := by
  simpa using h.times 2

theorem choose (p : Prop) [Decidable p] (hf : ZPoly n d f) (hg : ZPoly n d g) :
    ZPoly n d (fun x => if p then f x else g x) := by
  by_cases h : p
  · simpa [h] using hf
  · simpa [h] using hg

end GC.ZPoly

open GC
namespace FixedInput

inductive Glyph (d : ℕ)
  | blank
  | ix (i : Axis d)
  | ordinate
  | speed
  | level
  deriving DecidableEq, Fintype

abbrev Slot (d : ℕ) := Fin 4 → Glyph d
abbrev Register (d : ℕ) := Slot d → ℝ
abbrev Letters (d : ℕ) := Base d × ℝ
abbrev Signal (m d : ℕ) := Bank m × Vel d × Vel d

variable {d m n : ℕ}
open Glyph

def value (a : Glyph d) (z : Letters d) :=
  match a with
  | blank => 1
  | ix i => z.1.1 i
  | ordinate => z.1.2.1
  | speed => z.2
  | .level => z.1.2.2

def term (i : Slot d) (z : Letters d) := ∏ k, value (i k) z

def emptySlot (d : ℕ) : Slot d := fun _ => blank

def tuple (a b c e : Glyph d) : Slot d := ![a,b,c,e]

theorem term_tuple (a b c e : Glyph d) (z : Letters d) :
    term (tuple a b c e) z = (value a z * value b z) * (value c z * value e z) := by
  simp [term,tuple,Fin.prod_univ_succ,mul_assoc]

@[simp] theorem term_empty (z : Letters d) : term (emptySlot d) z = 1 := by
  simp [term,emptySlot,value]

theorem value_diff (a : Glyph d) : ContDiff ℝ 1 (value a) := by
  cases a <;> unfold value <;> fun_prop

theorem term_diff (i : Slot d) : ContDiff ℝ 1 (term i) := by
  unfold term
  have h := @value_diff d
  fun_prop

theorem value_z {z : Vec n → Letters d} (hz : Rows 1 z) (a : Glyph d) :
    ZPoly n 1 (fun t => value a (z t)) := by
  cases a with
  | blank => exact ZPoly.one
  | ix i => exact (hz.fst.fst.atIndex i).scalar
  | ordinate => exact hz.fst.snd.fst.scalar
  | speed => exact hz.snd.scalar
  | level => exact hz.fst.snd.snd.scalar

abbrev Signal.q (z : Signal m d) := z.1
abbrev Signal.nu (z : Signal m d) := z.2.1
abbrev Signal.p (z : Signal m d) := z.2.2

def vars (z : Signal m d) (X : Base d) : Letters d := (X,z.p.s)

structure Coefficient (f : Signal m d → ℝ) : Prop where
  smooth : ContDiff ℝ 1 f
  vanishes : ∀ q, f (q,0,0) = 0
  polynomial : ∀ {n} (u : Vec n → Signal m d), Rows 1 u → ZPoly n 2 (fun x => f (u x))

namespace Coefficient

variable {f g : Signal m d → ℝ}

theorem zero : Coefficient (fun _ : Signal m d => 0) :=
  ⟨contDiff_const,fun _ => rfl,fun _ _ => ZPoly.zero⟩

theorem add (h : Coefficient f) (k : Coefficient g) : Coefficient (fun z => f z + g z) :=
  ⟨h.smooth.add k.smooth,fun q => by simp [h.vanishes,k.vanishes],
    fun u hu => (h.polynomial u hu).add (k.polynomial u hu)⟩

theorem neg (h : Coefficient f) : Coefficient (fun z => -f z) :=
  ⟨h.smooth.neg,fun q => by simp [h.vanishes],
    fun u hu => (h.polynomial u hu).neg⟩

theorem sub (h : Coefficient f) (k : Coefficient g) : Coefficient (fun z => f z - g z) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem scale (h : Coefficient f) (b : ℤ) : Coefficient (fun z => (b:ℝ)*f z) :=
  ⟨contDiff_const.mul h.smooth,fun q => by simp [h.vanishes],
    fun u hu => (h.polynomial u hu).times b⟩

end Coefficient
end FixedInput
