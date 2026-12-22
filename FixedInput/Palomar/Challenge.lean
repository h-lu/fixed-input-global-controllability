module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Computability.Halting
public import Mathlib.Computability.Reduce

/-! Theorem 1.1 of the fixed-two-input paper, v1.0.0, pp. 1–2.
This statement imports only Mathlib. The construction, estimates and
particular implementation of switching all live in other modules. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Denumerable MvPolynomial
open scoped Classical
namespace FixedInput.Paper

abbrev State (n : ℕ) := Fin n → ℝ
abbrev Field (n : ℕ) := ℝ → State n → State n

variable {n : ℕ}

def Solution (f : Field n) (U : ℝ → ℝ) (x : ℝ → State n) (a b : ℝ) :=
  AbsolutelyContinuousOnInterval x a b ∧
  ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (f (U t) (x t)) t

/-- The cuts τ record the partial sums of the positive real durations d.
The right-hand value is used at a switch. For ℓ = 0, time is zero. -/
def Word (C : ℝ) (ℓ : ℕ) (σ d : Fin ℓ → ℝ) (U : ℝ → ℝ) :=
  (∀ i, σ i = -1 ∨ σ i = 1) ∧ (∀ i, 0 < d i) ∧
  (∀ t, U t = -C ∨ U t = C) ∧
  ∃ τ : Fin (ℓ+1) → ℝ, τ 0 = 0 ∧ τ (Fin.last ℓ) = ∑ i, d i ∧
    (∀ i : Fin ℓ, τ i.succ = τ i.castSucc + d i) ∧
    ∀ (i : Fin ℓ) (t : ℝ),
      (t ∈ Ico (τ i.castSucc) (τ i.succ) ∨ (t = ∑ j, d j) ∧ i.succ = Fin.last ℓ) →
        U t = C * σ i

/-- (1.2), including the order of the quantifiers over pairs and words. -/
def GCAt (f : Field n) (C : ℝ) :=
  ∀ P Q : State n, ∃ (ℓ : ℕ) (σ d : Fin ℓ → ℝ) (U : ℝ → ℝ) (x : ℝ → State n),
    Word C ℓ σ d U ∧ x 0 = P ∧ x (∑ i, d i) = Q ∧ Solution f U x 0 (∑ i, d i)

def GlobalSolutions (f : Field n) :=
  ∀ U : ℝ → ℝ, AEMeasurable U volume →
    (∀ a b : ℝ, ∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Icc a b), |U t| ≤ B) →
    ∀ (t₀ : ℝ) (P : State n), ∃! x : ℝ → State n,
      x t₀ = P ∧ ∀ a b, a ≤ b → Solution f U x a b

/-- The bound and ODE only concern the given interval. This includes all
measurable controls and even dispenses with a separate measurability premise. -/
def Trapped (f : Field n) (C : ℝ) :=
  ∃ S : Set (State n), IsClosed S ∧ (0 : State n) ∈ interior S ∧ S ≠ univ ∧
    ∀ a b : ℝ, a ≤ b → ∀ (U : ℝ → ℝ) (x : ℝ → State n),
      (∀ᵐ t ∂volume.restrict (Icc a b), |U t| ≤ C) →
      Solution f U x a b → x a ∈ S → x b ∈ S

/-! A monomial carries a signed numerator, a positive denominator and
two lists of indices, with multiplicity giving the exponent. The table
header records the dimension and the scalar input arity. -/
abbrev Monomial := ℤ × ℕ × List ℕ × List ℕ
abbrev Table := ℕ × ℕ × List (List Monomial)

def WellFormed (s : Table) :=
  s.2.1 = 1 ∧ 0 < s.1 ∧ s.2.2.length = s.1 ∧
  ∀ row ∈ s.2.2, ∀ t ∈ row, 0 < t.2.1 ∧
    (∀ i ∈ t.2.2.1, i < s.1) ∧ ∀ j ∈ t.2.2.2, j = 0

def evaluate (s : Table) : Field s.1 := fun u x h =>
  ((s.2.2.getD h.val []).map fun t =>
    (t.1 : ℝ) / (t.2.1 : ℝ) *
    (t.2.2.1.map fun i => if hi : i < s.1 then x ⟨i,hi⟩ else 0).prod *
    u ^ t.2.2.2.length).sum

def Valid (z : ℕ) := WellFormed (ofNat Table z)
def Success (z : ℕ) := GCAt (evaluate (ofNat Table z)) 1

def Represents (z : ℕ) (f : Field n) :=
  ∃ rows, ofNat Table z = (n,1,rows) ∧ Valid z ∧ evaluate (n,1,rows) = f

def Pi2 (P : ℕ → Prop) :=
  ∃ R : ℕ × ℕ × ℕ → Prop, ComputablePred R ∧ ∀ e, P e ↔ ∀ i, ∃ j, R (e,i,j)
def Sigma2 (P : ℕ → Prop) := Pi2 fun e => ¬P e

/-- Mathlib's ≤₀ requires a total computable many-one reduction. -/
def Complete (classOf : (ℕ → Prop) → Prop) (P : ℕ → Prop) :=
  classOf P ∧ ∀ Q, classOf Q → Q ≤₀ P

/-- Complements are taken among the specified codes, as on p. 5. -/
def Classified (domain : ℕ → Prop) :=
  Complete Pi2 (fun z => domain z ∧ Success z) ∧
  Complete Sigma2 (fun z => domain z ∧ ¬Success z)

def Tot (e : ℕ) := ∀ i, ((ofNat Nat.Partrec.Code e).eval i).Dom
def kappa (e : ℕ) := Nat.nth Nat.Prime e

abbrev PolynomialVector (n : ℕ) := Fin n → MvPolynomial (Fin n) ℤ
variable {k : ℕ}

/-- (1.3). Lean's zero-based last index k is the paper's n = k + 1. -/
def member (i j r : Fin (k+1)) (g : PolynomialVector (k+1)) (e : ℕ) :
    Field (k+1) := fun U X =>
  (fun h => aeval X (g h)) +
    ((kappa e : ℝ)^2 * X i * X j) • (Pi.single r 1 : State (k+1)) +
    U • (Pi.single (Fin.last k) 1 : State (k+1))

def amplitudes (f : Field n) := {C : ℝ | 0 < C ∧ GCAt f C}

structure Family (i j r : Fin (k+1)) (g : PolynomialVector (k+1)) (code : ℕ → ℕ) : Prop where
  distinct : i ≠ j ∧ i ≠ r ∧ j ≠ r
  before_last : i < Fin.last k ∧ j < Fin.last k ∧ r < Fin.last k
  quadratic : ∀ h, (g h).totalDegree ≤ 2
  at_origin : ∀ h, aeval (0 : State (k+1)) (g h) = 0
  absent : (g r).coeff (Finsupp.single i 1 + Finsupp.single j 1) = 0
  computable : Computable code
  injective : Function.Injective code
  represents : ∀ e, Represents (code e) (member i j r g e)
  decidable : ComputablePred (fun z => z ∈ Set.range code)
  both : Classified (fun z => z ∈ Set.range code)
  solutions : ∀ e, GlobalSolutions (member i j r g e)
  spectrum : ∀ e, amplitudes (member i j r g e) = if Tot e then Ici 1 else Ioi 1
  invariant : ∀ e C, 0 ≤ C → C ∉ amplitudes (member i j r g e) → Trapped (member i j r g e) C

def Theorem_1_1 :=
  ComputablePred Valid ∧ Classified Valid ∧
  ∃ (k : ℕ) (i j r : Fin (k+1)) (g : PolynomialVector (k+1)) (code : ℕ → ℕ),
    Family i j r g code

end FixedInput.Paper

/-! Statement-only challenge for the Palomar comparator, not a proof. -/
namespace FixedInputRegistry

theorem theorem_1_1 : FixedInput.Paper.Theorem_1_1 := by
  sorry

end FixedInputRegistry
