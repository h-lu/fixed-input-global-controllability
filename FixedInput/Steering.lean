module

public import FixedInput.Vertical
public import FixedInput.Barrier

/-! Choose the equilibrium only after bounding the two end corrections
uniformly over the entire closed interval of trial means. This avoids
a separate limiting change of equilibrium. -/
@[expose] public section
noncomputable section
open GC Set
namespace FixedInput
open Plan

variable {m d l : ℕ} {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
  [FiniteDimensional ℝ R] {e : (Vel d × R) ≃L[ℝ] Vec m} {T : Table d l}
  {κ μ C : ℝ} {g : Extra m d R}

theorem rest_transfer {K : Type} [TopologicalSpace K] [CompactSpace K]
    (h : Regular (world e T κ g)) (hfree : Free g) (hc : |μ| < C)
    (hk : 1 ≤ κ) {x y : K → World m d R} (hx : Continuous x) (hy : Continuous y)
    (ha : ∀ k, (x k).1 = dock m d R μ) (hb : ∀ k, (y k).1 = dock m d R μ)
    {X : Base d} (hgain : ∀ k,
      demand (x k).2.1.2.2 (y k).2.1.2.2 < atHold T κ μ X (charge X)) :
    Transfer (world e T κ g) C x y := by
  intro s hs hmem
  let r := dock m d R μ
  let φ := fun z : K × Core d × R => (z.1,r,z.2)
  have hφ : Continuous φ := continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  have hr (k : K) : φ (k,(y k).2) ∈ s := by
    have he : (r,(y k).2) = y k := Prod.ext (hb k).symm rfl
    simpa only [φ,he] using hmem k
  obtain ⟨w,hw,he⟩ := move_rest h hfree hc hk hx.snd hy.snd hgain
    _ (hs.preimage hφ) hr
  refine ⟨w,hw,fun k => ?_⟩
  have eq : (r,(x k).2) = x k := Prod.ext (ha k).symm rfl
  have h' := he k
  let z := act (world e T κ g) w k (r,(x k).2)
  have hz : (k,r,z.2) ∈ s := h'.2
  have hz' : (r,z.2) = z := Prod.ext h'.1.symm rfl
  rw [hz'] at hz
  simpa only [z,eq] using hz

theorem world_uniform {a : ℕ} (h : Regular (world e T (prime a) g))
    (hfree : Free g) (hc : Good a C) : Uniformly (world e T (prime a) g) C := by
  intro K _ _ x y hx hy
  let F := world e T (prime a) g
  let I := Icc (-C) C
  let r := fun b : K × I => dock m d R b.2.val
  have hr : Continuous r := by unfold r dock rest bias; fun_prop
  obtain ⟨v,hv,mv⟩ := fronts e (first d R) (first_onto d R) hc.positive
    (hx.fst.comp continuous_fst) hr
  obtain ⟨w,hw,mw⟩ := fronts e (first d R) (first_onto d R) hc.positive
    hr (hy.fst.comp continuous_fst)
  let A := fun b : K × I => act F v b (x b.1)
  let B := fun b : K × I => undo F w b (y b.1)
  have ha : Continuous A := hv.act_cont h continuous_id (hx.comp continuous_fst)
  have hb : Continuous B := hw.undo_cont h continuous_id (hy.comp continuous_fst)
  have eA (b) : (A b).1 = r b := ((world_front h).act v b _).trans (mv b)
  have eB (b) : (B b).1 = r b := by
    rw [show (B b).1 = _ from (world_front h).undo w b (y b.1)]
    change undo (frame e (first d R)) w b ((y ∘ Prod.fst) b).1 = _
    exact (congrArg (undo (frame e (first d R)) w b) (mw b).symm).trans
      (undo_act (pilot_regular e) w b (r b))
  let D := fun b => demand (A b).2.1.2.2 (B b).2.1.2.2
  have hd : Continuous D := by unfold D demand; fun_prop
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hd.continuousOn
  obtain ⟨μ,hμ,X,hX⟩ := gain T hc M
  let i : I := ⟨μ,abs_le.mp hμ.le⟩
  let j := fun k : K => (k,i)
  have hj : Continuous j := continuous_id.prodMk continuous_const
  have hm := rest_transfer h hfree hμ (prime_ge a) (ha.comp hj) (hb.comp hj)
    (fun k => eA (j k)) (fun k => eB (j k)) (X := X) (fun k =>
      ((le_abs_self (D (j k))).trans (hM _ (mem_univ _))).trans_lt hX)
  apply Transfer.trans h _ (Transfer.trans h hm _)
  · apply Transfer.of_plan (hv.bind hj)
    intro k
    rw [act_bind]
    rfl
  · apply Transfer.of_plan (hw.bind hj)
    intro k
    rw [act_bind]
    exact act_undo h w (j k) _

variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]

/-- Transport global solutions by a surjective change of variables.
Only the forward derivative is needed. -/
theorem projected_regular {F : ℝ → E → E} {G : ℝ → D → D} (h : Regular F)
    (hG : ContDiff ℝ 1 (Function.uncurry G)) {π : E → D} (hs : Function.Surjective π)
    (hd : ∀ u (x : ℝ → E) t, HasDerivAt x (F u (x t)) t →
      HasDerivAt (π ∘ x) (G u (π (x t))) t) : Regular G ∧ Respects F G π := by
  have h' : Regular G := by
    refine ⟨hG,fun u y => ?_⟩
    obtain ⟨p,rfl⟩ := hs y
    obtain ⟨x,hx,hv⟩ := h.exists_curve u p
    exact ⟨π ∘ x,congrArg π hx,fun t => hd u x t (hv t)⟩
  exact ⟨h',respect_of_deriv h h' _ hd⟩

omit [FiniteDimensional ℝ D] in
theorem Respects.inverse {F : ℝ → E → E} {G : ℝ → D → D} {π : E ≃ₜ D}
    (h : Respects F G π) : Respects G F π.symm := by
  intro u t x
  apply π.injective
  rw [π.apply_symm_apply,h,π.apply_symm_apply]

end FixedInput
