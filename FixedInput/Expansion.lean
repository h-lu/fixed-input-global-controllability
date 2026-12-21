module

public import FixedInput.Terms

/-! Finite expansion of the forcing. A short expression uses at
most two letters. Products of two short expressions fit in a slot. -/
@[expose] public section
noncomputable section
open GC GC.Test Finset
namespace FixedInput
open Glyph
variable {d m l : ℕ}

inductive Short : (Letters d → ℝ) → Prop where
  | atom (a b : Glyph d) : Short (fun z => value a z * value b z)
  | add {f g} : Short f → Short g → Short (fun z => f z + g z)
  | scale {f} : Short f → ∀ b : ℤ, Short (fun z => (b:ℝ)*f z)

namespace Short

theorem linear (a : Glyph d) : Short (value a) := by
  simpa only [show value (.blank : Glyph d) = fun _ => 1 by rfl,mul_one] using atom a blank

theorem one : Short (fun _ : Letters d => 1) := linear blank

theorem zero : Short (fun _ : Letters d => 0) := by simpa using (one (d := d)).scale 0

theorem square (a : Glyph d) : Short (fun z => value a z ^ 2) := by
  simpa only [pow_two] using atom a a

theorem sub {f g : Letters d → ℝ} (h : Short f) (k : Short g) :
    Short (fun z => f z-g z) := by simpa [sub_eq_add_neg] using h.add (k.scale (-1))

theorem sum {I : Type} [Fintype I] {f : Letters d → I → ℝ}
    (h : ∀ i, Short (fun z => f z i)) : Short (fun z => ∑ i, f z i) := by
  classical
  generalize (univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simpa using (zero (d := d))
  | @insert i s hi ih => simpa [Finset.sum_insert hi] using (h i).add ih

theorem norm : Short (fun z : Letters d => norm2 z.1.1) :=
  Short.sum (f := fun z i => (z.1.1 i)^2) (fun i => square (ix i))

theorem eqn (T : Table d l) (j : Fin l) :
    Short (fun z : Letters d => form T.A j (main z.1.1) (main z.1.1)) := by
  unfold form
  apply Short.sum
  intro i
  apply Short.sum
  intro k
  exact (atom (ix (some i)) (ix (some k))).scale (T.A j i k)

theorem window : Short (fun z : Letters d => W (main z.1.1 0) - z.1.2.1^2) := by
  let a : Glyph d := ix (some 0)
  apply Short.sub _ (square ordinate)
  convert (((linear a).scale 13).sub (square a)).sub (one.scale 42) using 1
  funext z
  simp [W,main,a,value]
  ring

theorem mismatch_eq (T : Table d l) :
    Short (fun z : Letters d => mismatch T z.1.1) :=
  (atom (ix (some T.index)) (ix none)).sub (square (ix (some 0)))

end Short

def Expanded (f : Signal m d → Base d → ℝ) : Prop :=
  ∃ t : Slot d → Signal m d → ℝ, (∀ i, Coefficient (t i)) ∧
    ∀ z X, f z X = ∑ i, t i z * term i (vars z X)

namespace Expanded

theorem atom {c : Signal m d → ℝ} (hc : Coefficient c) (i : Slot d) :
    Expanded (fun z X => c z * term i (vars z X)) := by
  classical
  refine ⟨fun j => if j = i then c else fun _ => 0,fun j => ?_,fun z X => ?_⟩
  · dsimp only
    split
    · exact hc
    · exact Coefficient.zero
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp

theorem add {f g : Signal m d → Base d → ℝ} (h : Expanded f) (k : Expanded g) :
    Expanded (fun z X => f z X + g z X) := by
  obtain ⟨a,ha,ea⟩ := h
  obtain ⟨b,hb,eb⟩ := k
  refine ⟨fun i z => a i z + b i z,fun i => (ha i).add (hb i),fun z X => ?_⟩
  simp only [ea,eb,add_mul,sum_add_distrib]

theorem scale {f : Signal m d → Base d → ℝ} (h : Expanded f) (b : ℤ) :
    Expanded (fun z X => (b:ℝ)*f z X) := by
  obtain ⟨a,ha,ea⟩ := h
  refine ⟨fun i z => (b:ℝ)*a i z,fun i => (ha i).scale b,fun z X => ?_⟩
  simp only [ea,mul_assoc,mul_sum]

theorem sub {f g : Signal m d → Base d → ℝ} (h : Expanded f) (k : Expanded g) :
    Expanded (fun z X => f z X - g z X) := by
  simpa [sub_eq_add_neg] using h.add (k.scale (-1))

theorem zero : Expanded (fun (_ : Signal m d) _ => 0) := by
  simpa using atom (Coefficient.zero (m := m)) (emptySlot d)

theorem sum {I : Type} [Fintype I] {f : Signal m d → Base d → I → ℝ}
    (h : ∀ i, Expanded (fun z X => f z X i)) :
    Expanded (fun z X => ∑ i, f z X i) := by
  classical
  generalize (univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simpa using (zero (d := d) (m := m))
  | @insert i s hi ih => simpa [Finset.sum_insert hi] using (h i).add ih

theorem prod {c : Signal m d → ℝ} (hc : Coefficient c) {A B : Letters d → ℝ}
    (ha : Short A) (hb : Short B) :
    Expanded (fun z X => c z * (A (vars z X) * B (vars z X))) := by
  induction ha with
  | atom a b =>
    induction hb with
    | atom u v => simpa only [term_tuple] using atom hc (tuple a b u v)
    | add _ _ i j => simpa only [mul_add] using i.add j
    | scale _ n ih =>
      convert ih.scale n using 1
      funext z X
      ring
  | add _ _ i j => simpa only [add_mul,mul_add] using i.add j
  | scale _ n ih =>
    convert ih.scale n using 1
    funext z X
    ring

theorem simple {c : Signal m d → ℝ} (hc : Coefficient c) {A : Letters d → ℝ}
    (ha : Short A) : Expanded (fun z X => c z * A (vars z X)) := by
  simpa only [mul_one] using prod hc ha Short.one

theorem square {c : Signal m d → ℝ} (hc : Coefficient c) {A : Letters d → ℝ}
    (ha : Short A) : Expanded (fun z X => c z * (A (vars z X))^2) := by
  simpa only [pow_two] using prod hc ha ha

theorem constant {c : Signal m d → ℝ} (hc : Coefficient c) :
    Expanded (fun z _ => c z) := by simpa only [mul_one] using simple hc Short.one

end Expanded
end FixedInput
