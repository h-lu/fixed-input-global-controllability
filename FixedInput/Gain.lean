module

public import FixedInput.Core

/-! The points where the damping equation raises the height arbitrarily
far, and the independent planar and downward controls at the origin. -/
@[expose] public section
noncomputable section
open GC GC.Test Real Finset
namespace FixedInput
variable {d l e : ℕ} {C : ℝ} (T : Table d l)

def loaded (e : ℕ) (k : Fin (d+1) → ℤ) : Pos d
  | none => 2*π / prime e
  | some i => period (k i)

def site (e : ℕ) (k : Fin (d+1) → ℤ) : Base d := (loaded e k,√(W (2*π)),0)

theorem period_test {k} (h : solution T.A k) (j : Fin l) :
    form T.A j (period ∘ k) (period ∘ k) = 0 := by
  have he : form T.A j (period ∘ k) (period ∘ k) =
      (↑(∑ i, ∑ t, T.A j i t * (k i * k t)) : ℝ) * (2*π)^2 := by
    unfold form
    push_cast
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun t _ => ?_
    simp only [Function.comp_apply,period]
    ring
  rw [he,h.2 j]
  simp

theorem loaded_gap {k} (h : T.Selected e k) :
    gap T (prime e) (loaded e k) (√(W (2*π))) = 0 := by
  have hc (i : Axis d) : (θ (prime e) (loaded e k) i).1 = 1 := by
    cases i with
    | none =>
      have hp : (prime e:ℝ) ≠ 0 := by linarith [prime_ge e]
      simp [θ,freq,loaded,mul_div_cancel₀ _ hp]
    | some i => simp [θ,freq,loaded,period,cos_int_mul_two_pi]
  have h0 : main (loaded e k) 0 = 2*π := by simp [main,loaded,period,h.1.1]
  have hm : mismatch T (loaded e k) = 0 := by
    rw [mismatch,h0]
    change period (k T.index) * (2*π / prime e) - _ = 0
    rw [h.2,period,Int.cast_natCast]
    have hp : 0 < (prime e : ℝ) := by linarith [prime_ge e]
    field_simp
    ring
  have hw : 0 ≤ W (2*π) := mul_nonneg (by linarith [pi_gt_three]) (by linarith [pi_lt_d2])
  have he (j : Fin l) : form T.A j (main (loaded e k)) (main (loaded e k)) = 0 :=
    period_test T h.1 j
  simp [gap,penalty,h0,sq_sqrt hw,he,hm,hc]

abbrev Knobs (d : ℕ) := ℝ × Planes d × ℝ

def atHold (T : Table d l) (κ μ : ℝ) (X : Base d) (a : Knobs d) :=
  exp X.2.2 * force T κ X.1 X.2.1 X.2.2 1 a.1 a.2.1 a.2.2 μ

def charge (X : Base d) : Knobs d := (1+norm2 X.1,0,0)

theorem gain (hg : Good e C) (B : ℝ) : ∃ μ, |μ| < C ∧ ∃ X,
    B < atHold T (prime e) μ X (charge X) := by
  obtain ⟨k,hk,μ,hμ,hh⟩ := T.high hg B
  refine ⟨μ,hμ,site e k,?_⟩
  have hleak : leak (prime e) (loaded e k) 1 0 = 0 := by
    simp [leak,pairing,horizontal,square]
  simpa [atHold,charge,site,force,loaded_gap T hk,hleak,drive,
    show main (loaded e k) = period ∘ k from rfl] using hh

theorem reset (κ μ : ℝ) (z : Planes d) (δ : ℝ) :
    atHold T κ μ 0 (0,z,δ) = -2-δ^2 := by
  have he : pairing κ 0 z = horizontal z := by simp [pairing,θ,horizontal]
  simp [atHold,force,leak,norm2,he,drive,main]
  ring

theorem hold_continuous (κ μ : ℝ) :
    Continuous (fun z : Base d × Knobs d => atHold T κ μ z.1 z.2) := by
  unfold atHold force drive main gap leak pairing horizontal square norm2 θ penalty
    mismatch main W form
  fun_prop

end FixedInput
