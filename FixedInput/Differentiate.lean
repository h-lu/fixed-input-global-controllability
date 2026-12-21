module

public import FixedInput.Coefficients

/-! Differentiation of the padded products. In the r equation, one
factor of the quadratic term stays in the monomial and the other
becomes a linear coefficient. -/
@[expose] public section
noncomputable section
open GC Finset
namespace FixedInput
open Glyph
variable {m d n : ℕ}

def linearPart (a : Glyph d) (z : Signal m d) :=
  match a with
  | blank => 0
  | ix i => z.p.u i
  | ordinate => z.p.t
  | speed => z.nu.s
  | .level => z.p.b

def changePart (a : Glyph d) (z : Signal m d) :=
  if a = Glyph.level then z.p.s else 0

def rate (a : Glyph d) (z : Signal m d) := linearPart a z - changePart a z * z.p.s

def matrix (z : Signal m d) (i j : Slot d) : ℝ :=
  ∑ k, ((if Function.update i k blank = j then linearPart (i k) z else 0) -
    (if Function.update i k speed = j then changePart (i k) z else 0))

theorem linear_part_diff (a : Glyph d) : ContDiff ℝ 1 (linearPart (m := m) a) := by
  cases a with
  | blank => exact contDiff_const
  | ix i => exact (contDiff_apply ℝ (fun _ => ℝ) i).comp contDiff_snd.snd.fst.fst
  | ordinate => exact contDiff_snd.snd.fst.snd.fst
  | speed => exact contDiff_snd.fst.snd.fst
  | level => exact contDiff_snd.snd.fst.snd.snd

theorem matrix_diff (i j : Slot d) : ContDiff ℝ 1 (fun z : Signal m d => matrix z i j) := by
  unfold matrix
  apply ContDiff.sum
  intro k _
  apply ContDiff.sub
  · split_ifs
    · exact linear_part_diff _
    · exact contDiff_const
  · unfold changePart
    split_ifs <;> first | exact contDiff_const | unfold Signal.p Vel.s; fun_prop

theorem linear_part_z {z : Vec n → Signal m d} (h : Rows 1 z) (a : Glyph d) :
    ZPoly n 1 (fun x => linearPart a (z x)) := by
  cases a with
  | blank => exact ZPoly.zero
  | ix i => exact (h.snd.snd.fst.fst.atIndex i).scalar
  | ordinate => exact h.snd.snd.fst.snd.fst.scalar
  | speed => exact h.snd.fst.snd.fst.scalar
  | level => exact h.snd.snd.fst.snd.snd.scalar

theorem matrix_z {z : Vec n → Signal m d} (h : Rows 1 z) (i j : Slot d) :
    ZPoly n 1 (fun x => matrix (z x) i j) := by
  unfold matrix
  apply ZPoly.sum
  intro k
  exact ZPoly.sub (ZPoly.choose _ (linear_part_z h _) ZPoly.zero)
    (ZPoly.choose _ (ZPoly.choose _ h.snd.snd.snd.fst.scalar ZPoly.zero) ZPoly.zero)

theorem matrix_zero (q : Bank m) (i j : Slot d) :
    matrix (q,0,0) i j = 0 := by
  have h (a : Glyph d) : linearPart a ((q,0,0) : Signal m d) = 0 := by
    cases a <;> simp [linearPart,Signal.p,Signal.nu,Vel.u,Vel.t,Vel.b,Vel.s]
  simp [matrix,h,changePart,Signal.p,Vel.s]

theorem matrix_rule (z : Signal m d) (X : Base d) (i : Slot d) :
    ∑ j, matrix z i j * term j (vars z X) =
      ∑ k, (linearPart (i k) z * term (Function.update i k blank) (vars z X) -
        changePart (i k) z * term (Function.update i k speed) (vars z X)) := by
  simp only [matrix,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp [sub_mul,Finset.sum_sub_distrib,ite_mul]

theorem letter_deriv {Z : ℝ → Signal m d} {X : ℝ → Base d} {t : ℝ}
    (hp : HasDerivAt (fun s => (Z s).p) (Z t).nu t)
    (hx : HasDerivAt X (baseRate (Z t).p) t) (a : Glyph d) :
    HasDerivAt (fun s => value a (vars (Z s) (X s))) (rate a (Z t)) t := by
  have hv := hasDerivWithinAt_univ.mpr hp
  have hu := hasDerivWithinAt_univ.mpr hx
  cases a with
  | blank =>
    simp only [value,rate,linearPart,changePart,reduceCtorEq,ite_false,zero_mul,sub_zero]
    exact hasDerivAt_const ..
  | ix i =>
    simp only [value,rate,linearPart,changePart,reduceCtorEq,ite_false,zero_mul,sub_zero]
    exact hasDerivAt_pi.mp (hasDerivWithinAt_univ.mp (deriv_fst hu)) i
  | ordinate =>
    simp only [value,rate,linearPart,changePart,reduceCtorEq,ite_false,zero_mul,sub_zero]
    have h := hasDerivWithinAt_univ.mp (deriv_fst (deriv_snd hu))
    exact h
  | speed =>
    simp only [value,rate,linearPart,changePart,reduceCtorEq,ite_false,zero_mul,sub_zero]
    exact hasDerivWithinAt_univ.mp (deriv_fst (deriv_snd hv))
  | level =>
    simp only [value,rate,linearPart,changePart,ite_true,← pow_two]
    exact hasDerivWithinAt_univ.mp (deriv_snd (deriv_snd hu))

theorem term_deriv {Z : ℝ → Signal m d} {X : ℝ → Base d} {t : ℝ}
    (hp : HasDerivAt (fun s => (Z s).p) (Z t).nu t)
    (hx : HasDerivAt X (baseRate (Z t).p) t) (i : Slot d) :
    HasDerivAt (fun s => term i (vars (Z s) (X s)))
      (∑ j, matrix (Z t) i j * term j (vars (Z t) (X t))) t := by
  have h := letter_deriv hp hx
  rw [matrix_rule]
  convert (h (i 0)).mul ((h (i 1)).mul ((h (i 2)).mul (h (i 3)))) using 1
  · funext s
    simp [term,Fin.prod_univ_succ]
  · simp [rate,term,Fin.sum_univ_succ,Fin.prod_univ_succ,Function.update,
      show ∀ z : Letters d, value blank z = 1 from fun _ => rfl,
      show ∀ z : Letters d, value speed z = z.2 from fun _ => rfl,vars]
    ring

end FixedInput
