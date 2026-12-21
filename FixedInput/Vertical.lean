module

public import FixedInput.CoreMove

/-! Arbitrary terminal values of the auxiliary coefficients.
The correction is chosen after fixing the core approximation. -/
@[expose] public section
noncomputable section
open GC Set Real
namespace FixedInput
open Plan

variable {m d l : ℕ} {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]

def waiting (m d : ℕ) (μ : ℝ) (η : R) : Pilot m d R := ((bias m μ,(0,η)),0)

/-- At zero velocities the auxiliary directions can be prescribed
by a continuous right inverse. This is proved for the explicit lift. -/
def Free (g : Extra m d R) : Prop :=
  ∃ A B : Base d × R → R, Continuous A ∧ Continuous B ∧
    (∀ X r, A (X,B (X,r)) = r) ∧
    ∀ (μ t : ℝ) (X : Base d) (ρ η : R),
      g (waiting m d μ (t • η)) X ρ = t • A (X,η)

variable {e : (Vel d × R) ≃L[ℝ] Vec m} {T : Table d l}
  {κ μ C : ℝ} {g : Extra m d R}

theorem Free.fixed (h : Free g) (e : (Vel d × R) ≃L[ℝ] Vec m)
    (T : Table d l) (κ μ : ℝ) (z : Core d × R) :
    world e T κ g μ (dock m d R μ,z) = 0 := by
  obtain ⟨_,_,_,_,_,hg⟩ := h
  have h' := hg μ 0 z.1.1 z.2 0
  rw [zero_smul,zero_smul] at h'
  exact Prod.ext (pilot_still e μ 0 0) (Prod.ext (rest_core T κ μ _) h')

variable [FiniteDimensional ℝ R] {K : Type} [TopologicalSpace K] [CompactSpace K]

theorem vertical_hold (h : Regular (world e T κ g)) (μ : ℝ)
    {t : ℝ} (ht : 0 < t) (Z : Core d) (ρ η b : R)
    (hg : ∀ r, g (waiting m d μ (t • η)) Z.1 r = t • b) :
    go (world e T κ g) μ t⁻¹ (waiting m d μ (t • η),Z,ρ) =
      (waiting m d μ (t • η),Z,ρ+b) := by
  let p := waiting m d μ (t • η)
  let y := fun s : ℝ => (p,Z,ρ + s • t • b)
  have hp : pilot e μ p = 0 := pilot_still e μ _ _
  have hd (s : ℝ) : HasDerivAt y (world e T κ g μ (y s)) s := by
    have he : world e T κ g μ (y s) = (0,0,t • b) :=
      Prod.ext hp (Prod.ext (rest_core T κ μ Z) (hg _))
    rw [he]
    exact (hasDerivAt_const s p).prodMk ((hasDerivAt_const s Z).prodMk
      (by simpa using ((hasDerivAt_id' s).smul_const (t • b)).const_add ρ))
  simpa [y,p,inv_smul_smul₀ ht.ne'] using h.unique μ hd t⁻¹

theorem move_extra (h : Regular (world e T κ g)) (hfree : Free g) (hc : |μ| < C)
    {x : K → Core d × R} {r : K → R} (hx : Continuous x) (hr : Continuous r) :
    RestMove (world e T κ g) C μ x (fun k => ((x k).1,r k)) := by
  have hs := hfree.fixed e T κ μ
  obtain ⟨A,B,ha,hb,hinv,hg⟩ := hfree
  let η := fun k => B ((x k).1.1,r k-(x k).2)
  have hη : Continuous η := hb.comp (hx.fst.fst.prodMk (hr.sub hx.snd))
  let p := fun z : K × Scale => waiting m d μ (z.2.val • η z.1)
  have hp : Continuous p := by unfold p waiting; fun_prop
  let Φ := fun z : K × Core d × R => (z.2.1,z.2.2 + A (z.2.1.1,η z.1))
  have hΦ : Continuous Φ := continuous_snd.fst.prodMk
    (continuous_snd.snd.add (ha.comp
      (continuous_snd.fst.fst.prodMk (hη.comp continuous_fst))))
  have he : (fun k => Φ (k,x k)) = fun k => ((x k).1,r k) := by
    funext k
    simp [Φ,η,hinv]
  rw [← he]
  refine operate (first_onto d R) h (world_front h) hc hs hp (fun _ => rfl)
    (fun k => by simp [p,waiting,rest]) hΦ (fun i => i.val⁻¹)
    (fun k i hi => ⟨by positivity,?_⟩) hx
  exact fun z => vertical_hold h μ hi z.1 z.2 (η k) _ (fun t => hg μ _ _ t _)

theorem move_rest (h : Regular (world e T κ g)) (hfree : Free g) (hc : |μ| < C)
    (hk : 1 ≤ κ) {x y : K → Core d × R} (hx : Continuous x) (hy : Continuous y)
    {X : Base d} (hgain : ∀ k,
      demand (x k).1.2.2 (y k).1.2.2 < atHold T κ μ X (charge X)) :
    RestMove (world e T κ g) C μ x y := by
  intro s hs hmem
  let F := world e T κ g
  let r := dock m d R μ
  let φ := fun z : K × Core d => (z.1,z.2,(y z.1).2)
  have hφ : Continuous φ :=
    continuous_fst.prodMk (continuous_snd.prodMk (hy.snd.comp continuous_fst))
  obtain ⟨v,hv,hv'⟩ := move_core (reduced_regular h) hk hc hx.fst hy.fst hgain
    _ (hs.preimage hφ) hmem
  let a := fun k => act F v k (r,x k)
  have ha : Continuous a := hv.act_cont h continuous_id (continuous_const.prodMk hx)
  have he (k : K) : (a k).1 = r ∧ (k,(a k).2.1,(y k).2) ∈ s := by
    have h' : (basePart (a k)).1 = r ∧ (k,(basePart (a k)).2,(y k).2) ∈ s := by
      rw [show basePart (a k) = _ from (world_projects h).act v k (r,x k)]
      exact hv' k
    exact h'
  obtain ⟨w,hw,hw'⟩ := move_extra h hfree hc ha.snd hy.snd s hs (fun k => (he k).2)
  refine ⟨v++w,hv.append hw,fun k => ?_⟩
  rw [act_append]
  have hh : (r,(a k).2) = a k := Prod.ext (he k).1.symm rfl
  have h' := hw' k
  change (act F w k (r,(a k).2)).1 = r ∧ (k,(act F w k (r,(a k).2)).2) ∈ s at h'
  rwa [hh] at h'

end FixedInput
