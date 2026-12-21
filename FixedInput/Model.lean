module

public import FixedInput.Positions
public import Bridge.DriftSyntax
public import Mathlib.Algebra.MvPolynomial.CommRing

/-! Equation (1.3). The fixed part is a vector of actual integer
multivariate polynomials, with a coefficient equality in that ring. -/
@[expose] public section
noncomputable section
open GC GC.Target MvPolynomial
namespace FixedInput

def mixed {n : ℕ} (i j : Fin n) := Finsupp.single i (1:ℕ) + Finsupp.single j 1

structure Model (k : ℕ) where
  i : Fin (k+1)
  j : Fin (k+1)
  r : Fin (k+1)
  ij : i ≠ j
  ir : i ≠ r
  jr : j ≠ r
  i_last : i ≠ Fin.last k
  j_last : j ≠ Fin.last k
  r_last : r ≠ Fin.last k
  g : Fin (k+1) → ZForm (k+1)
  degree : ∀ h, (g h).totalDegree ≤ 2
  zero : ∀ h, aeval (0 : Vec (k+1)) (g h) = 0
  absent : (g r).coeff (mixed i j) = 0

namespace Model

variable {k : ℕ} (M : Model k)

def fixed (x : Vec (k+1)) : Vec (k+1) := fun h => aeval x (M.g h)

def member (a : ℕ) (x : Vec (k+1)) :=
  M.fixed x + ((prime a:ℝ)^2 * x M.i * x M.j) • (Pi.single M.r 1 : Vec (k+1))

def field (a : ℕ) (u : ℝ) (x : Vec (k+1)) := M.member a x + u • Wire.last k

def amplitudes (a : ℕ) := {C : ℝ | 0 < C ∧ Controls (M.field a) C}

theorem integer (a : ℕ) (i : Fin (k+1)) :
    ZPoly (k+1) 2 (fun x => M.member a x i) := by
  have h : ZPoly (k+1) 2 (fun x => (prime a:ℝ)^2*x M.i*x M.j) := by
    simpa [pow_two,mul_assoc] using
      (ZPoly.times ((Poly.var M.i).mul (Poly.var M.j)) (prime a)).times (prime a)
  apply (of_form (M.degree i)).add
  by_cases hi : i = M.r
  · simpa [hi] using h
  · simpa [Pi.single_eq_of_ne hi] using ZPoly.zero (n := k+1) (d := 2)

theorem at_zero (a : ℕ) : M.member a 0 = 0 := by
  ext i
  simp [member,fixed,M.zero]

theorem analytic (a : ℕ) : JointAnalytic (M.field a) := by
  have hpoly {n d : ℕ} {f : Vec n → ℝ} (h : ZPoly n d f) : APaths f := by
    induction h with
    | const _ => exact APaths.const _
    | var i => exact APaths.id.coord i
    | add _ _ h1 h2 => exact h1.add h2
    | mul _ _ h1 h2 => exact h1.mul h2
    | mono _ _ h' => exact h'
  have hv : APaths (M.member a) := APaths.components (fun i => hpoly (M.integer a i))
  exact (hv.comp APaths.fst).add (APaths.snd.smul (APaths.const _))

end Model

private theorem zero_mixed {n : ℕ} {i j p q : Fin n} (hip : i ≠ p) (hiq : i ≠ q) :
    (X p * X q : ZForm n).coeff (mixed i j) = 0 := by
  have hn : mixed p q ≠ mixed i j := by
    intro h
    have hh := DFunLike.congr_fun h i
    simp [mixed,Finsupp.single_apply,hip.symm,hiq.symm] at hh
    omega
  rw [show X p * X q = (monomial (mixed p q) (1*1) : ZForm n) from monomial_mul_monomial]
  simp [coeff_monomial,hn]

/-- The fixed output row is s v₂ − b z₂. Neither product contains u◇. -/
theorem model_of_rows {k : ℕ} (i j r b s v : Fin (k+1))
    (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r)
    (hi : i ≠ Fin.last k) (hj : j ≠ Fin.last k) (hr : r ≠ Fin.last k)
    (hib : i ≠ b) (his : i ≠ s) (hiv : i ≠ v)
    (D : Vec (k+1) → Vec (k+1)) (hd : ∀ a, ZPoly (k+1) 2 (fun x => D x a))
    (hz : D 0 = 0) (he : ∀ x, D x r = -x b * x r + x s * x v) :
    ∃ M : Model k, M.i = i ∧ M.j = j ∧ M.r = r ∧ M.fixed = D := by
  let p : ZForm (k+1) := X s * X v - X b * X r
  have hdeg : p.totalDegree ≤ 2 := by
    have hh (x y : Fin (k+1)) : (X x * X y : ZForm (k+1)).totalDegree ≤ 2 :=
      (totalDegree_mul _ _).trans (by simp)
    exact (totalDegree_sub _ _).trans (max_le (hh s v) (hh b r))
  have h0 : p.coeff (mixed i j) = 0 := by
    simp only [p,coeff_sub,zero_mixed his hiv,zero_mixed hib hir,sub_zero]
  choose g hg eg using fun a => to_form (hd a)
  let G := fun a => if a = r then p else g a
  have hG (a) : (G a).totalDegree ≤ 2 := by unfold G; split; exact hdeg; exact hg a
  have eG (x : Vec (k+1)) (a) : aeval x (G a) = D x a := by
    unfold G
    split
    next h => subst a; rw [he]; simp [p]; ring
    next => exact (eg a x).symm
  exact ⟨⟨i,j,r,hij,hir,hjr,hi,hj,hr,G,hG,fun a => by rw [eG,hz]; rfl,
    by simpa [G] using h0⟩,rfl,rfl,rfl,funext fun x => funext (eG x)⟩

end FixedInput
