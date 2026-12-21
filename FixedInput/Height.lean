module

public import FixedInput.Body

/-! Both changes of height on the entire state space. The free
registers need never satisfy an initialization constraint. -/
@[expose] public section
noncomputable section
open GC Real
namespace FixedInput
variable {m d l : ℕ} {T : Table d l}

theorem fstD {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {z : ℝ → E × F} {v t}
    (h : HasDerivAt z v t) : HasDerivAt (fun s => (z s).1) v.1 t :=
  hasDerivWithinAt_univ.mp (deriv_fst (hasDerivWithinAt_univ.mpr h))

theorem sndD {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {z : ℝ → E × F} {v t}
    (h : HasDerivAt z v t) : HasDerivAt (fun s => (z s).2) v.2 t :=
  hasDerivWithinAt_univ.mp (deriv_snd (hasDerivWithinAt_univ.mpr h))

def linearHeight (z : Signal m d) (X : Base d) (ρ : Register d) (h : ℝ) :=
  h + ∑ i, ρ i * term i (vars z X)

def readH (T : Table d l) (z : Signal m d) (X : Base d) (ρ : Register d) (h : ℝ) :=
  linearHeight z X ρ h + (z.q 0).re * coeff T X z.p

variable {Z : ℝ → Signal m d} {X : ℝ → Base d} {ρ : ℝ → Register d} {h : ℝ → ℝ}
  {η : Register d} {t u : ℝ}

theorem coeff_deriv (T : Table d l)
    (hp : HasDerivAt (fun s => (Z s).p) (Z t).nu t)
    (hx : HasDerivAt X (baseRate (Z t).p) t) :
    HasDerivAt (fun s => coeff T (X s) (Z s).p) (coeffRate T (Z t) (X t)) t := by
  have hs := fstD (sndD hp)
  have hi := hasDerivAt_pi.mp (fstD hx) (some T.gain)
  convert (hs.pow 2).mul hi using 1
  · rfl
  simp [coeffRate,baseRate,main,Vel.u,Vel.s,mul_assoc,add_comm]

theorem real_rate (hq : HasDerivAt (fun s => (Z s).q)
    (Rotor.fly (m+1) u (Z t).q) t) :
    HasDerivAt (fun s => ((Z s).q 0).re) (-((Z t).q 0).im+u) t := by
  have h' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp hq 0)
  simpa [Rotor.fly,Rotations.freq,Function.comp_def] using! h'

theorem linear_height_deriv (A : Expansion m T)
    (hp : HasDerivAt (fun s => (Z s).p) (Z t).nu t)
    (hx : HasDerivAt X (baseRate (Z t).p) t)
    (hr : HasDerivAt ρ (rack A (Z t) η (X t) (ρ t)) t)
    (hh : HasDerivAt h (resetRate (Z t) η (h t)) t) :
    HasDerivAt (fun s => linearHeight (Z s) (X s) (ρ s) (h s))
      (-(Z t).p.b * linearHeight (Z t) (X t) (ρ t) (h t) + translated T (Z t) (X t)) t := by
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (hasDerivAt_pi.mp hr i).mul (term_deriv hp hx i)
  unfold linearHeight
  rw [← rack_identity A _ η]
  exact hh.fun_add hs

theorem read_height_deriv (A : Expansion m T)
    (hq : HasDerivAt (fun s => (Z s).q) (Rotor.fly (m+1) u (Z t).q) t)
    (hp : HasDerivAt (fun s => (Z s).p) (Z t).nu t)
    (hx : HasDerivAt X (baseRate (Z t).p) t)
    (hr : HasDerivAt ρ (rack A (Z t) η (X t) (ρ t)) t)
    (hh : HasDerivAt h (resetRate (Z t) η (h t)) t) :
    HasDerivAt (fun s => readH T (Z s) (X s) (ρ s) (h s))
      (-(Z t).p.b * readH T (Z t) (X t) (ρ t) (h t) +
        power T (X t) (Z t).p + coeff T (X t) (Z t).p * u) t := by
  have hl := linear_height_deriv A hp hx hr hh
  convert hl.fun_add ((real_rate hq).mul (coeff_deriv T hp hx)) using 1
  · rfl
  simp only [translated,readH]
  ring

abbrev Body.front (x : Body m d) := x.1.1.1.1
abbrev Body.base (x : Body m d) := x.1.1.1.2
abbrev Body.planes (x : Body m d) := x.1.1.2
abbrev Body.rho (x : Body m d) := x.1.2

def readV (T : Table d l) (κ : ℝ) (x : Body m d) :=
  height κ x.base x.planes (readH T (sample x.front) x.base x.rho x.2)

def liftBody (T : Table d l) (κ : ℝ) (x : Body m d) : World m d (Register d) :=
  (x.front,(x.base,x.planes,readV T κ x),x.rho)

theorem lift_deriv (e : Acc d ≃L[ℝ] Vec m) (A : Expansion m T) {κ : ℝ} (hk : 1 ≤ κ)
    (u : ℝ) (x : ℝ → Body m d) (t : ℝ)
    (hx : HasDerivAt x (physical e A κ u (x t)) t) :
    HasDerivAt (liftBody T κ ∘ x) (world e T κ (extra A) u (liftBody T κ (x t))) t := by
  rw [physical_eq] at hx
  have h₁ := fstD hx
  have h₂ := fstD h₁
  have h₃ := fstD h₂
  have h₄ := fstD h₃
  let z := fun s => sample (x s).front
  have hh := read_height_deriv (Z := z) (X := fun s => (x s).base)
    (ρ := fun s => (x s).rho) (h := fun s => (x s).2) (η := (x t).front.1.2.2)
    (u := u) A (fstD (fstD h₄)) (sndD h₄) (sndD h₃) (sndD h₁) (sndD hx)
  have hv := height_deriv (T := T) (U := u) (p := (x t).front.2)
    hk (sndD h₃) (sndD h₂) hh
  exact h₄.prodMk (((sndD h₃).prodMk ((sndD h₂).prodMk hv)).prodMk (sndD h₁))

end FixedInput
