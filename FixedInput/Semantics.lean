module

public import Bridge.Partition
public import Bridge.Targets
public import Bridge.Endpoint

/-! Free arrival, one scalar, two values. A Boolean records only a sign.
The total time and the partition may both depend on the ordered pair. -/
@[expose] public section
noncomputable section
open GC Set MeasureTheory
namespace FixedInput

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def level (C : ℝ) (b : Bool) : ℝ := if b then C else -C

def pairField (f : ℝ → E → E) (C : ℝ) : Bool → E → E :=
  fun b => f (level C b)

/-- Equation (1.2). Strict increasing cuts in `Frozen.Control` give positive
real durations. The empty partition has time zero. -/
def Controls (f : ℝ → E → E) (C : ℝ) : Prop :=
  ∀ x y, ∃ T ≥ 0, Frozen.Steers (pairField f C) x T y

theorem controls_iff [CompleteSpace E] {f : ℝ → E → E}
    (hf : ∀ u, Continuous (f u)) (C : ℝ) :
    Controls f C ↔ Global (pairField f C) := by
  unfold Controls Global
  simp only [Frozen.steers_iff, reach_iff_trajectory (F := pairField f C)
    (fun b => hf (level C b))]

theorem controls_words [CompleteSpace E] {f : ℝ → E → E}
    (hf : ∀ u, Continuous (f u)) (C : ℝ) :
    Controls f C ↔ ∀ x y, ∃ w, Run (pairField f C) x w y := by
  rw [controls_iff hf]
  constructor
  · intro h x y
    obtain ⟨_,_,w,_,hw⟩ := h x y
    exact ⟨w,hw⟩
  · intro h x y
    obtain ⟨w,hw⟩ := h x y
    exact ⟨_,hw.duration_nonneg,w,rfl,hw⟩

/-- Locally essentially bounded Lebesgue measurable signals. -/
def Admissible (u : ℝ → ℝ) : Prop :=
  AEMeasurable u volume ∧ ∀ a b : ℝ, ∃ M : ℝ, ∀ᵐ t ∂volume.restrict (Icc a b), |u t| ≤ M

def SolvesOn (f : ℝ → E → E) (u : ℝ → ℝ) (x : ℝ → E) (a b : ℝ) : Prop :=
  AbsolutelyContinuousOnInterval x a b ∧
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (f (u t) (x t)) t

/-- A single solution on the entire real line, with arbitrary initial time. -/
def CompleteFlow (f : ℝ → E → E) : Prop :=
  ∀ u, Admissible u → ∀ (a : ℝ) (p : E),
    ∃! x : ℝ → E, x a = p ∧ ∀ s t, s ≤ t → SolvesOn f u x s t

/-- This quantifies over *all* solutions on each interval. No input bound
or regularity assumption outside the interval is used. -/
def Obstruction (f : ℝ → E → E) (C : ℝ) : Prop :=
  ∃ S : Set E, IsClosed S ∧ (0 : E) ∈ interior S ∧ S ≠ univ ∧
    ∀ a b : ℝ, a ≤ b → ∀ (u : ℝ → ℝ) (x : ℝ → E),
      (∀ᵐ t ∂volume.restrict (Icc a b), |u t| ≤ C) →
      SolvesOn f u x a b → x a ∈ S → x b ∈ S

theorem Obstruction.excludes {f : ℝ → E → E} {C : ℝ}
    (h : Obstruction f C) (hc : 0 ≤ C) : ¬ Controls f C := by
  obtain ⟨S,_,h0,hS,hinv⟩ := h
  intro hgc
  apply hS
  apply Set.eq_univ_of_forall
  intro y
  obtain ⟨T,hT,u,x,_,hx,hy,hac,hode⟩ := hgc 0 y
  have hbound : ∀ᵐ t ∂volume.restrict (Icc 0 T), |level C (u t)| ≤ C :=
    .of_forall fun t => by cases u t <;> simp [level,abs_of_nonneg hc]
  rw [← hy]
  exact hinv 0 T hT (level C ∘ u) x hbound ⟨hac,hode⟩ (hx.symm ▸ interior_subset h0)

open GC.Target Denumerable

/-- Rational monomial tables, including a scalar input arity check. -/
def Valid (e : ℕ) := inputOK e ∧ (ofNat System e).2.1 = 1

def scalar (s : System) (u : ℝ) := field s (fun _ => u)

def Success (e : ℕ) := Controls (scalar (ofNat System e)) 1

end FixedInput
