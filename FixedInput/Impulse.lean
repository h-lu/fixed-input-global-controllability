module

public import FixedInput.Loops

/-! Second moments of loops change the next block while restoring
the acceleration. The three pulse types add under concatenation. -/
@[expose] public section
noncomputable section
open GC Real
namespace FixedInput

variable {m : ℕ} {N P : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ N]
  [FiniteDimensional ℝ P] (e : N ≃L[ℝ] Vec m) (L : N →L[ℝ] P)

def FrameLoop (p : P) :=
  ∃ w, Forward w ∧ perform (frame e L) w 0 = ((0,0),p)

theorem frame_loops (hL : Function.Surjective L) (p : P) : FrameLoop e L p := by
  apply cone_full {y | FrameLoop e L y} _ _ _ p
  · rintro x ⟨v,hv,ha⟩ y ⟨w,hw,hb⟩
    refine ⟨v++w,hv.append hw,?_⟩
    rw [perform_append,ha,frame_offset e L hb]
    simp
  · rintro x ⟨v,hv,ha⟩ r hr
    refine ⟨modulate 0 (√r) v,hv.modulated 0 _,?_⟩
    simpa [shift,ha,sq_sqrt hr] using! frame_word e L 0 (√r) v 0 0 0
  · intro x
    obtain ⟨b,rfl⟩ := hL x
    obtain ⟨v,hv,a,ha⟩ := frame_jet_loop e L b
    obtain ⟨w,hw,c,hc⟩ := frame_jet_loop e L (-b)
    refine ⟨a+duration w • L b+c,fun n =>
      ⟨v++[((0:ℝ),(n:ℝ))]++w,(hv.append (Forward.one (Nat.cast_nonneg _) 0)).append hw,?_⟩⟩
    have hd := frame_dwell e L 0 n b a
    rw [bias_zero] at hd
    rw [perform_append,perform_append,ha,perform,perform,hd,frame_offset e L hc,
      add_neg_cancel]
    congr 1
    abel

def QPulse (w : Word ℝ) (q : Bank m) :=
  ∀ z, perform (Rotor.fly (m+1)) w z = z+q

def NPulse (μ : ℝ) (w : Word ℝ) (x : N) :=
  ∀ b, perform (jet e) w (bias m μ,b) = (bias m μ,b+x)

def PPulse (μ : ℝ) (w : Word ℝ) (x : P) :=
  ∀ p, perform (frame e L) w ((bias m μ,0),p) = ((bias m μ,0),p+x)

variable {e L} {μ : ℝ} {v w : Word ℝ}

theorem QPulse.add {q r : Bank m} (h : QPulse v q) (h' : QPulse w r) :
    QPulse (v++w) (q+r) := by intro z; rw [perform_append,h,h',add_assoc]

omit [FiniteDimensional ℝ N] in
theorem NPulse.add {x y : N} (h : NPulse e μ v x) (h' : NPulse e μ w y) :
    NPulse e μ (v++w) (x+y) := by intro b; rw [perform_append,h,h',add_assoc]

omit [FiniteDimensional ℝ N] [FiniteDimensional ℝ P] in
theorem PPulse.add {x y : P} (h : PPulse e L μ v x) (h' : PPulse e L μ w y) :
    PPulse e L μ (v++w) (x+y) := by intro b; rw [perform_append,h,h',add_assoc]

theorem NPulse.scale {x : N} (h : perform (jet e) w 0 = (0,x))
    {r : ℝ} (hr : 0 ≤ r) (μ : ℝ) : NPulse e μ (modulate μ (√r) w) (r • x) := by
  intro b
  simpa [h,sq_sqrt hr] using jet_word e μ (√r) w b 0

theorem PPulse.scale {x : P} (h : perform (frame e L) w 0 = ((0,0),x))
    {r : ℝ} (hr : 0 ≤ r) (μ : ℝ) : PPulse e L μ (modulate μ (√r) w) (r • x) := by
  intro b
  simpa [h,sq_sqrt hr,shift] using frame_word e L μ (√r) w 0 b 0

end FixedInput
