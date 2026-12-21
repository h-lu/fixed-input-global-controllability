module

public import FixedInput.Cone

/-! A quadratic observation of the periodic driver. Each component of
the acceleration compares a squared real part with one reference mode.
The real parts vanish at every constant-input equilibrium. -/
@[expose] public section
noncomputable section
open GC Rotations Real
namespace FixedInput
open Rotor

abbrev Bank (m : ℕ) := Rotations.Planes (m+1)
abbrev Jet (m : ℕ) (N : Type) := Bank m × N
abbrev Frame (m : ℕ) (N P : Type) := Jet m N × P

variable {m : ℕ} {N P : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

def observation (q : Bank m) : Vec m :=
  fun j => (q j.succ).re^2 - (q 0).re^2

def bias (m : ℕ) (μ : ℝ) : Bank m := μ • center (m+1)

theorem bias_re (μ : ℝ) (i : Fin (m+1)) : (bias m μ i).re = 0 := by
  simp [bias,center,Complex.div_re]

theorem observation_scale (μ a : ℝ) (q : Bank m) :
    observation (bias m μ + a • q) = a^2 • observation q := by
  ext j
  simp [observation,bias_re]
  ring

theorem observation_bias (m : ℕ) (μ : ℝ) : observation (bias m μ) = 0 := by
  ext j
  simp [observation,bias_re]

theorem observation_diff (m : ℕ) : ContDiff ℝ 1 (@observation m) := by
  apply contDiff_pi.mpr
  intro i
  have h (j : Fin (m+1)) : ContDiff ℝ 1 (fun q : Bank m => (q j).re) :=
    Complex.reCLM.contDiff.comp (contDiff_apply ℝ (fun _ => ℂ) j)
  exact ((h i.succ).pow 2).sub ((h 0).pow 2)

variable (e : N ≃L[ℝ] Vec m) (L : N →L[ℝ] P)

def jetDrift (z : Jet m N) : Jet m N :=
  (omega (m+1) z.1,e.symm (observation z.1))

def jet (u : ℝ) (z : Jet m N) : Jet m N :=
  (fly (m+1) u z.1,e.symm (observation z.1))

def frameDrift (z : Frame m N P) : Frame m N P := (jetDrift e z.1,L z.1.2)

def frame (u : ℝ) (z : Frame m N P) : Frame m N P := (jet e u z.1,L z.1.2)

def wire (m : ℕ) (N P : Type) [Zero N] [Zero P] : Frame m N P :=
  ((fun _ => 1,0),0)

theorem frame_form (u : ℝ) (z : Frame m N P) :
    frame e L u z = frameDrift e L z + u • wire m N P := by
  simp [frame,jet,fly,frameDrift,jetDrift,wire,Prod.mk_add_mk]

theorem jet_diff : ContDiff ℝ 1 (jetDrift e) :=
  ((omega (m+1)).contDiff.prodMk (e.symm.contDiff.comp (observation_diff m))).comp contDiff_fst

theorem frame_diff : ContDiff ℝ 1 (frameDrift e L) :=
  ((jet_diff e).prodMk (L.contDiff.comp contDiff_snd)).comp contDiff_fst

variable [FiniteDimensional ℝ N]

theorem jet_tower : Tower (jetDrift e) := by
  let := FiniteDimensional.completeSpace ℝ N
  exact (Tower.linear (omega (m+1))).integrate (e.symm.contDiff.comp (observation_diff m))

theorem jet_regular : Regular (jet e) := by
  have h : jet e = fun u z => jetDrift e z + u • ((fun _ => 1),0) := by
    funext u z
    simp [jet,fly,jetDrift,Prod.mk_add_mk]
  rw [h]
  exact (jet_tower e).regular (jet_diff e) _

theorem jet_proj : Respects (jet e) (fly (m+1)) Prod.fst :=
  respect_of_deriv (jet_regular e) (regular _) _ (fun _ _ _ h =>
    hasDerivWithinAt_univ.mp (deriv_fst (hasDerivWithinAt_univ.mpr h)))

theorem jet_shift (μ a u t : ℝ) (b : N) (z : Jet m N) :
    go (jet e) (μ + a*u) t (bias m μ + a • z.1,b + a^2 • z.2) =
      (bias m μ + a • (go (jet e) u t z).1,b + a^2 • (go (jet e) u t z).2) := by
  have hf := jet_regular e
  let x := fun s => go (jet e) u s z
  have rate (q : Bank m) :
      fly (m+1) (μ+a*u) (bias m μ+a • q) = a • fly (m+1) u q := by
    rw [fly,fly,map_add,map_smul,add_smul,mul_smul,smul_add]
    have h : omega (m+1) (bias m μ) + μ • (fun _ => (1:ℂ)) = 0 := centered (p := m+1) μ
    rw [add_add_add_comm,h,zero_add]
  have h := hf.unique (μ+a*u)
    (x := fun s => (bias m μ+a • (x s).1,b+a^2 • (x s).2)) (fun s => by
      have hd := hasDerivWithinAt_univ.mpr (hf.deriv u z s)
      have h1 := (hasDerivWithinAt_univ.mp (deriv_fst hd)).const_smul a
      have h2 := (hasDerivWithinAt_univ.mp (deriv_snd hd)).const_smul (a^2)
      simpa only [jet,rate,observation_scale,map_smul,x] using!
        (h1.const_add (bias m μ)).prodMk (h2.const_add b)) t
  simpa only [x,hf.zero] using h

theorem jet_word (μ a : ℝ) (w : Word ℝ) (b : N) (z : Jet m N) :
    perform (jet e) (modulate μ a w) (bias m μ+a • z.1,b+a^2 • z.2) =
      (bias m μ+a • (perform (jet e) w z).1,b+a^2 • (perform (jet e) w z).2) := by
  induction w generalizing z with
  | nil => rfl
  | cons c w ih =>
    change perform _ (modulate μ a w) (go _ (μ+a*c.1) c.2 _) = _
    rw [jet_shift]
    exact ih _

theorem jet_offset (w : Word ℝ) (q : Bank m) (b : N) :
    perform (jet e) w (q,b) =
      ((perform (jet e) w (q,0)).1,b+(perform (jet e) w (q,0)).2) := by
  have hw : modulate 0 1 w = w := by simp [modulate]
  simpa [bias,hw] using jet_word e 0 1 w b (q,0)

theorem jet_word_fst (w : Word ℝ) (z : Jet m N) :
    (perform (jet e) w z).1 = perform (fly (m+1)) w z.1 := by
  induction w generalizing z with
  | nil => rfl
  | cons c w ih => rw [perform,perform,ih,jet_proj e]

variable [FiniteDimensional ℝ P]

theorem frame_tower : Tower (frameDrift e L) := by
  let := FiniteDimensional.completeSpace ℝ P
  exact (jet_tower e).integrate (L.contDiff.comp contDiff_snd)

theorem frame_regular : Regular (frame e L) := by
  rw [show frame e L = _ from funext fun u => funext (frame_form e L u)]
  exact (frame_tower e L).regular (frame_diff e L) _

theorem frame_proj : Respects (frame e L) (jet e) Prod.fst :=
  respect_of_deriv (frame_regular e L) (jet_regular e) _ (fun _ _ _ h =>
    hasDerivWithinAt_univ.mp (deriv_fst (hasDerivWithinAt_univ.mpr h)))

end FixedInput
