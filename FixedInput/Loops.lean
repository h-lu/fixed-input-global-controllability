module

public import FixedInput.Orbit

/-! Arbitrary second-order increments with zero terminal driver.
The cone consists of finite positive-time constructions (with harmless
zero times allowed). Arbitrary amplitudes here are scaled down later. -/
@[expose] public section
noncomputable section
open GC Real
namespace FixedInput
open Rotor

variable {m : ℕ} {N P : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ N]
  (e : N ≃L[ℝ] Vec m)

@[simp] theorem modulate_id (w : Word ℝ) : modulate 0 1 w = w := by simp [modulate]

@[simp] theorem bias_zero (m : ℕ) : bias m 0 = 0 := by simp [bias]

theorem jet_cycles (q : Bank m) (b : N) (n : ℕ) :
    go (jet e) 0 (n*period) (q,b) = (q,b+(n:ℝ) • e.symm (output q)) := by
  induction n with
  | zero => simp [(jet_regular e).zero]
  | succ n ih =>
    push_cast
    rw [add_mul,one_mul,add_comm _ period,(jet_regular e).add,ih,cycle_jet,add_smul,one_smul,
      add_assoc]

theorem jet_offset_of_eq {w : Word ℝ} {q r : Bank m} {b : N}
    (h : perform (jet e) w (q,0) = (r,b)) (y : N) :
    perform (jet e) w (q,y) = (r,y+b) := by rw [jet_offset,h]

theorem jet_position (q r : Bank m) :
    ∃ w, Forward w ∧ ∃ b, perform (jet e) w (q,0) = (r,b) := by
  obtain ⟨w,hw,he⟩ := all_kicks (r-q)
  refine ⟨w,hw,_,Prod.ext ?_ rfl⟩
  rw [jet_word_fst]
  simpa using he 1 q

def JetLoop (b : N) := ∃ w, Forward w ∧ perform (jet e) w 0 = (0,b)

theorem jet_loops (b : N) : JetLoop e b := by
  apply cone_full {y | JetLoop e y} _ _ _ b
  · rintro x ⟨v,hv,ha⟩ y ⟨w,hw,hb⟩
    refine ⟨v++w,hv.append hw,?_⟩
    rw [perform_append,ha,jet_offset_of_eq e hb]
  · rintro x ⟨v,hv,ha⟩ r hr
    refine ⟨modulate 0 (√r) v,hv.modulated 0 _,?_⟩
    simpa [ha,sq_sqrt hr] using! jet_word e 0 (√r) v 0 0
  · intro x
    obtain ⟨q,hq⟩ := output_surj (e x)
    obtain ⟨v,hv,a,ha⟩ := jet_position e 0 q
    obtain ⟨w,hw,c,hc⟩ := jet_position e q 0
    refine ⟨a+c,fun n =>
      ⟨v++[(0,n*period)]++w,(hv.append (Forward.one
        (mul_nonneg (Nat.cast_nonneg _) positive.le) 0)).append hw,?_⟩⟩
    change perform _ _ ((0:Bank m),(0:N)) = _
    rw [perform_append,perform_append,ha,perform,perform,jet_cycles,hq,
      e.symm_apply_apply,jet_offset_of_eq e hc,add_right_comm]

variable [FiniteDimensional ℝ P] (L : N →L[ℝ] P)

def shift (μ a : ℝ) (b : N) (c : P) (z : Frame m N P) : Frame m N P :=
  ((bias m μ + a • z.1.1,b+a^2 • z.1.2),c+a^2 • z.2)

theorem frame_shift (μ a u t : ℝ) (b : N) (c : P) (z : Frame m N P) :
    go (frame e L) (μ+a*u) t (shift μ a b c z) =
      shift μ a b (c + t • L b) (go (frame e L) u t z) := by
  let y := fun s => go (frame e L) u s z
  have hf := frame_regular e L
  have he (s : ℝ) :
      (shift μ a b (c+s • L b) (y s)).1 =
        go (jet e) (μ+a*u) s (shift μ a b c z).1 := by
    simp only [shift,y,jet_shift]
    rw [frame_proj e L u s z]
  have h := hf.unique (μ+a*u)
    (x := fun s => shift μ a b (c+s • L b) (y s)) (fun s => by
      have h1 := (jet_regular e).deriv (μ+a*u) (shift μ a b c z).1 s
      have h2 := hasDerivWithinAt_univ.mp (deriv_snd
        (hasDerivWithinAt_univ.mpr (hf.deriv u z s)))
      have hp := (((hasDerivAt_id' s).smul_const (L b)).const_add c).fun_add
        (h2.const_smul (a^2))
      have he' := funext he
      rw [← he',← he] at h1
      apply h1.prodMk
      simpa only [one_smul,y,shift,frame,map_add,map_smul] using! hp) t
  simpa [y,hf.zero] using h

theorem frame_word (μ a : ℝ) (w : Word ℝ) (b : N) (c : P) (z : Frame m N P) :
    perform (frame e L) (modulate μ a w) (shift μ a b c z) =
      shift μ a b (c + duration w • L b) (perform (frame e L) w z) := by
  induction w generalizing z c with
  | nil => simp [modulate,perform,duration]
  | cons d w ih =>
    change perform _ (modulate μ a w) (go _ (μ+a*d.1) d.2 _) = _
    rw [frame_shift,ih,perform,duration,add_smul,add_assoc]

theorem frame_word_fst (w : Word ℝ) (z : Frame m N P) :
    (perform (frame e L) w z).1 = perform (jet e) w z.1 := by
  induction w generalizing z with
  | nil => rfl
  | cons c w ih => rw [perform,perform,ih,frame_proj e L]

theorem frame_offset {w : Word ℝ} {x : N} {y : P}
    (h : perform (frame e L) w 0 = ((0,x),y)) (b : N) (c : P) :
    perform (frame e L) w ((0,b),c) = ((0,b+x),c+duration w • L b+y) := by
  simpa [shift,h] using frame_word e L 0 1 w b c 0

theorem frame_jet_loop (x : N) :
    ∃ w, Forward w ∧ ∃ y, perform (frame e L) w 0 = ((0,x),y) := by
  obtain ⟨w,hw,h⟩ := jet_loops e x
  exact ⟨w,hw,_,Prod.ext ((frame_word_fst e L w 0).trans h) rfl⟩

theorem frame_dwell (μ t : ℝ) (b : N) (c : P) :
    go (frame e L) μ t ((bias m μ,b),c) = ((bias m μ,b),c+t • L b) := by
  have hf := frame_regular e L
  have h := hf.unique μ (x := fun s => ((bias m μ,b),c+s • L b)) (fun s => by
    have hg : jet e μ (bias m μ,b) = 0 := by
      rw [jet,observation_bias,map_zero]
      exact Prod.ext (centered (p := m+1) μ) rfl
    rw [frame,hg]
    exact (hasDerivAt_const s (bias m μ,b)).prodMk
      (by simpa using ((hasDerivAt_id' s).smul_const (L b)).const_add c)) t
  simpa using h

end FixedInput
