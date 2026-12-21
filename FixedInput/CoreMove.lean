module

public import FixedInput.Layers

/-! Uniform steering of the core from rest to rest. The required
forcing is determined from the initial and final V alone. -/
@[expose] public section
noncomputable section
open GC Real
namespace FixedInput

def demand (v w : ℝ) :=
  (w + 2*(1-exp (-1)) - exp (-1)*(exp (-1)*v)) / (exp (-1)*(1-exp (-1)))

theorem demand_ok {v w G : ℝ} (h : demand v w < G) :
    w < exp (-1) * relax 1 v G - 2*(1-exp (-1)) := by
  have h' := (div_lt_iff₀ (mul_pos (exp_pos (-1)) decay_pos)).mp h
  simp only [relax,smul_eq_mul]
  linarith

variable {m d l : ℕ} {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
  [FiniteDimensional ℝ R] {e : (Vel d × R) ≃L[ℝ] Vec m} {T : Table d l}
  {κ μ C : ℝ} {K : Type} [TopologicalSpace K] [CompactSpace K]

theorem move_travel (h : Regular (reduced e T κ)) (hk : 1 ≤ κ) (hc : |μ| < C)
    {B : K → Base d} {x : K → Core d} (hb : Continuous B) (hx : Continuous x) :
    RestMove (reduced e T κ) C μ x (fun k => travel κ (B k) (x k)) := by
  let p := fun b : K × Scale =>
    (((bias m μ,0),(b.2.val • B b.1,0)) : Pilot m d R)
  have hp : Continuous p := by unfold p; fun_prop
  have h0 (k : K) : p (k,0) = dock m d R μ := by simp [p,dock,rest]
  refine operate (first_onto d R) h (reduced_front h) hc (reduced_still e T κ μ)
    hp (fun _ => rfl) h0 (Φ := fun z => travel κ (B z.1) z.2)
    ((travel_cont κ).comp ((hb.comp continuous_fst).prodMk continuous_snd))
    (fun i => 1*i.val⁻¹) (fun k i hi => ?_) hx
  exact ⟨by positivity,fun z => lift_hold h (slow_travel T hk hi μ (B k) z)⟩

theorem move_hold (h : Regular (reduced e T κ)) (hc : |μ| < C)
    {a : K → Knobs d} {x : K → Core d} (ha : Continuous a) (hx : Continuous x) :
    RestMove (reduced e T κ) C μ x (fun k => hold T κ μ (a k) (x k)) := by
  let p := fun b : K × Scale =>
    (((bias m μ,0),setup b.2.val (a b.1)) : Pilot m d R)
  have hp : Continuous p := by unfold p setup; fun_prop
  have h0 (k : K) : p (k,0) = dock m d R μ := by simp [p,setup,dock,rest]
  refine operate (first_onto d R) h (reduced_front h) hc (reduced_still e T κ μ)
    hp (fun _ => rfl) h0 (Φ := fun z => hold T κ μ (a z.1) z.2)
    ((hold_cont T κ μ).comp ((ha.comp continuous_fst).prodMk continuous_snd))
    (fun i => 1*(i.val^2)⁻¹) (fun k i hi => ?_) hx
  exact ⟨by positivity,fun z => lift_hold h (slow_hold T κ μ (a k) hi z)⟩

theorem move_core (h : Regular (reduced e T κ)) (hk : 1 ≤ κ) (hc : |μ| < C)
    {x y : K → Core d} (hx : Continuous x) (hy : Continuous y)
    {X : Base d} (hgain : ∀ k, demand (x k).2.2 (y k).2.2 < atHold T κ μ X (charge X)) :
    RestMove (reduced e T κ) C μ x y := by
  let B := fun k => X - (x k).1
  let a := fun k => travel κ (B k) (x k)
  let b := fun k => hold T κ μ (charge X) (a k)
  let c := fun k => travel κ (-X) (b k)
  have hB : Continuous B := continuous_const.sub hx.fst
  have ha : Continuous a := (travel_cont κ).comp (hB.prodMk hx)
  have hb : Continuous b := (hold_cont T κ μ).comp (continuous_const.prodMk ha)
  have hC : Continuous c := (travel_cont κ).comp (continuous_const.prodMk hb)
  have hX (k : K) : (a k).1 = X := by simp [a,B,travel]
  have hbase (k : K) : (c k).1 = 0 := by simp [c,b,travel,hold,hX]
  have hgt (k : K) : (y k).2.2 < exp (-1)*(c k).2.2 - 2*(1-exp (-1)) := by
    simpa only [c,b,travel,hold,hX] using! demand_ok (hgain k)
  let pre := fun k => swing κ (-(y k).1) (y k).2.1
  have hpre : Continuous pre := (swing_cont κ).comp (hy.fst.neg.prodMk hy.snd.fst)
  let D : K → Knobs d := fun k =>
    (0,adjust (c k).2.1 (pre k),drop (c k).2.2 (y k).2.2)
  have hd : Continuous D := by unfold D adjust drop; fun_prop
  let target : K → Core d := fun k => (0,pre k,(y k).2.2)
  have ht : Continuous target := continuous_const.prodMk (hpre.prodMk hy.snd.snd)
  have hreset : (fun k => hold T κ μ (D k) (c k)) = target := by
    funext k
    have e1 : (c k) = (0,(c k).2.1,(c k).2.2) := Prod.ext (hbase k) rfl
    exact (congrArg (hold T κ μ (D k)) e1).trans
      (reset_exact T κ μ _ (pre k) _ _ (hgt k))
  have hfinal : (fun k => travel κ (y k).1 (target k)) = y := by
    funext k
    simp [target,pre,travel,swing_cancel hk]
  have h1 := move_travel h hk hc hB hx
  have h2 := move_hold h hc (continuous_const (y := charge X)) ha
  have h3 := move_travel h hk hc (continuous_const (y := -X)) hb
  have h4 := move_hold h hc hd hC
  have h5 := move_travel h hk hc hy.fst ht
  rw [hreset] at h4
  rw [hfinal] at h5
  exact RestMove.trans h (reduced_front h) h1 (RestMove.trans h (reduced_front h) h2
    (RestMove.trans h (reduced_front h) h3 (RestMove.trans h (reduced_front h) h4 h5)))

end FixedInput
