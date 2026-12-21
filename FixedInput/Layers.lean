module

public import FixedInput.Rest
public import FixedInput.Hold

/-! Reduced and full states in the height coordinate V. The last
block R will hold the freely initialized monomial coefficients. -/
@[expose] public section
noncomputable section
open GC GC.Test Set Real
namespace FixedInput

abbrev Pilot (m d : ℕ) (R : Type) := Frame m (Vel d × R) (Vel d)
abbrev Reduced (m d : ℕ) (R : Type) := Pilot m d R × Core d
abbrev World (m d : ℕ) (R : Type) := Pilot m d R × Core d × R

variable {m d l : ℕ} {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]

def first (d : ℕ) (R : Type) [NormedAddCommGroup R] [NormedSpace ℝ R] :=
  ContinuousLinearMap.fst ℝ (Vel d) R

theorem first_onto (d : ℕ) (R : Type) [NormedAddCommGroup R] [NormedSpace ℝ R] :
    Function.Surjective (first d R) := fun p => ⟨(p,0),rfl⟩

variable (e : (Vel d × R) ≃L[ℝ] Vec m) (T : Table d l) (κ : ℝ)

abbrev dock (m d : ℕ) (R : Type) [Zero R] (μ : ℝ) : Pilot m d R :=
  rest m (Vel d × R) (Vel d) μ

def pilot := frame e (first d R)

def reduced (u : ℝ) (z : Reduced m d R) :=
  (pilot e u z.1,core T κ u z.1.2 z.2)

abbrev Extra (m d : ℕ) (R : Type) := Pilot m d R → Base d → R → R

def world (g : Extra m d R) (u : ℝ) (z : World m d R) :=
  (pilot e u z.1,core T κ u z.1.2 z.2.1,g z.1 z.2.1.1 z.2.2)

def basePart (z : World m d R) : Reduced m d R := (z.1,z.2.1)

theorem core_smooth :
    ContDiff ℝ 1 (fun z : ℝ × Vel d × Core d => core T κ z.1 z.2.1 z.2.2) := by
  unfold core baseRate planeRate rhs force drive main gap leak pairing horizontal square
    norm2 θ penalty mismatch main W form
  unfold Vel.u Vel.t Vel.a Vel.b Vel.s Vel.v Vel.w
  fun_prop

theorem pilot_still (μ : ℝ) (η : R) (p : Vel d) :
    pilot e μ ((bias m μ,(0,η)),p) = 0 := by
  simp only [pilot,frame,jet,observation_bias,map_zero]
  exact Prod.ext (Prod.ext (Rotor.centered (p := m+1) μ) rfl) rfl

theorem reduced_still (μ : ℝ) (Z : Core d) :
    reduced e T κ μ (dock m d R μ,Z) = 0 :=
  Prod.ext (pilot_still e μ 0 0) (rest_core T κ μ Z)

variable [FiniteDimensional ℝ R]

theorem pilot_regular : Regular (pilot e) := frame_regular e _

theorem reduced_diff : ContDiff ℝ 1 (Function.uncurry (reduced e T κ)) :=
  ((pilot_regular e).smooth.comp (contDiff_fst.prodMk contDiff_snd.fst)).prodMk
    ((core_smooth T κ).comp
      (contDiff_fst.prodMk (contDiff_snd.fst.snd.prodMk contDiff_snd.snd)))

theorem world_diff {g : Extra m d R}
    (hg : ContDiff ℝ 1 (fun z : Pilot m d R × Base d × R => g z.1 z.2.1 z.2.2)) :
    ContDiff ℝ 1 (Function.uncurry (world e T κ g)) := by
  exact ((pilot_regular e).smooth.comp (contDiff_fst.prodMk contDiff_snd.fst)).prodMk
    (((core_smooth T κ).comp
      (contDiff_fst.prodMk (contDiff_snd.fst.snd.prodMk contDiff_snd.snd.fst))).prodMk
    (hg.comp (contDiff_snd.fst.prodMk (contDiff_snd.snd.fst.fst.prodMk
      contDiff_snd.snd.snd))))

omit [FiniteDimensional ℝ R] in
theorem project_deriv {g : Extra m d R} {u : ℝ} {x : ℝ → World m d R} {t : ℝ}
    (h : HasDerivAt x (world e T κ g u (x t)) t) :
    HasDerivAt (basePart ∘ x) (reduced e T κ u (basePart (x t))) t := by
  have hd := hasDerivWithinAt_univ.mpr h
  exact hasDerivWithinAt_univ.mp ((deriv_fst hd).prodMk (deriv_fst (deriv_snd hd)))

variable {e T κ} {g : Extra m d R}

theorem reduced_regular (h : Regular (world e T κ g)) : Regular (reduced e T κ) := by
  refine ⟨reduced_diff ..,fun u z => ?_⟩
  obtain ⟨x,hx,hd⟩ := h.exists_curve u (z.1,z.2,0)
  exact ⟨basePart ∘ x,by rw [Function.comp_apply,hx]; rfl,
    fun t => project_deriv e T κ (hd t)⟩

theorem world_projects (h : Regular (world e T κ g)) :
    Respects (world e T κ g) (reduced e T κ) basePart :=
  respect_of_deriv h (reduced_regular h) _ (fun _ _ _ => project_deriv e T κ)

theorem world_front (h : Regular (world e T κ g)) :
    Respects (world e T κ g) (pilot e) Prod.fst :=
  respect_of_deriv h (pilot_regular e) _ (fun _ _ _ hd =>
    hasDerivWithinAt_univ.mp (deriv_fst (hasDerivWithinAt_univ.mpr hd)))

theorem reduced_front (h : Regular (reduced e T κ)) :
    Respects (reduced e T κ) (pilot e) Prod.fst :=
  respect_of_deriv h (pilot_regular e) _ (fun _ _ _ hd =>
    hasDerivWithinAt_univ.mp (deriv_fst (hasDerivWithinAt_univ.mpr hd)))

theorem lift_hold (h : Regular (reduced e T κ)) {μ t : ℝ}
    {p : Vel d} {Z Y : Core d} (hs : Segment (core T κ μ p) Z t Y) :
    go (reduced e T κ) μ t (((bias m μ,0),p),Z) = (((bias m μ,0),p),Y) := by
  obtain ⟨ht,x,h0,h1,hd⟩ := hs
  apply h.eq_of_segment
  let r : Pilot m d R := ((bias m μ,0),p)
  refine ⟨ht,fun s => (r,x s),Prod.ext rfl h0,Prod.ext rfl h1,fun s hs => ?_⟩
  have hp : pilot e μ r = 0 := pilot_still e μ 0 p
  rw [reduced,hp]
  exact (hasDerivWithinAt_const s _ r).prodMk (hd s hs)

end FixedInput
