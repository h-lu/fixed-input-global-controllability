module

public import FixedInput.Semantics
public import Mathlib.Analysis.ODE.ExistUnique

/-! Global nonautonomous Lipschitz equations. A symmetric exponential
weight gives a single contraction for positive and negative times, even
when the Lipschitz bound is unbounded on the line. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Real Filter Topology
open scoped NNReal
namespace FixedInput

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem primitive_deriv {g : ℝ → E} (hg : Continuous g) (a t : ℝ) :
    HasDerivAt (fun s => ∫ z in a..s, g z) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable a t)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

namespace GlobalODE
variable {k : ℝ → ℝ}

private def clock (k : ℝ → ℝ) (a t : ℝ) := ∫ s in a..t, 2 * k s

private def weight (k : ℝ → ℝ) (a t : ℝ) :=
  exp (clock k a t) + exp (-clock k a t)

private theorem one_le (k : ℝ → ℝ) (a t : ℝ) : 1 ≤ weight k a t := by
  unfold weight
  linarith [add_one_le_exp (clock k a t),add_one_le_exp (-clock k a t)]

private theorem pos (k : ℝ → ℝ) (a t : ℝ) : 0 < weight k a t :=
  zero_lt_one.trans_le (one_le ..)

private theorem wc (hk : Continuous k) (a : ℝ) : Continuous (weight k a) := by
  have h : Continuous (clock k a) := continuous_iff_continuousAt.mpr fun t =>
    (primitive_deriv (continuous_const.mul hk) a t).continuousAt
  exact h.rexp.add h.neg.rexp

omit [CompleteSpace E] in
private theorem estimate (hk : Continuous k) (a t : ℝ) {M : ℝ} (hm : 0 ≤ M)
    (g : ℝ → E) (hg : ∀ s, ‖g s‖ ≤ M * (k s * weight k a s)) :
    ‖∫ s in a..t, g s‖ ≤ M / 2 * weight k a t := by
  let G := fun s => M / 2 * (exp (clock k a s) - exp (-clock k a s))
  let v := fun s => M * (k s * weight k a s)
  have hv : Continuous v := continuous_const.mul (hk.mul (wc hk a))
  have der (s : ℝ) : HasDerivAt G (v s) s := by
    have h : HasDerivAt (clock k a) (2*k s) s :=
      primitive_deriv (continuous_const.mul hk) a s
    convert (h.exp.sub h.neg.exp).const_mul (M/2) using 1
    simp only [v,weight,Pi.neg_apply]
    ring
  have gz : G a = 0 := by simp [G,clock]
  have b (x y : ℝ) (hxy : x ≤ y) : ‖∫ s in x..y, g s‖ ≤ G y - G x := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => der s)
      (hv.intervalIntegrable x y)]
    exact intervalIntegral.norm_integral_le_of_norm_le hxy
      (.of_forall fun s _ => hg s) (hv.intervalIntegrable x y)
  rcases le_total a t with h|h
  · apply (b a t h).trans
    rw [gz,sub_zero]
    exact mul_le_mul_of_nonneg_left (by unfold weight; linarith [exp_pos (-clock k a t)]) (by positivity)
  · rw [intervalIntegral.integral_symm]
    rw [norm_neg]
    apply (b t a h).trans
    rw [gz,zero_sub]
    unfold G weight
    nlinarith [mul_nonneg hm (exp_pos (clock k a t)).le]

variable {f : ℝ → E → E}

def IVP (f : ℝ → E → E) (a : ℝ) (p : E) (y : ℝ → E) : Prop :=
  y a = p ∧ ∀ t, HasDerivAt y (f t (y t)) t

omit [CompleteSpace E] in
theorem unique (hk : Continuous k) (hk0 : ∀ t, 0 ≤ k t)
    (lip : ∀ t x y, ‖f t x - f t y‖ ≤ k t * ‖x-y‖)
    {a : ℝ} {p : E} {y z : ℝ → E} (hy : IVP f a p y) (hz : IVP f a p z) :
    y = z := by
  funext t
  let l := min a t - 1
  let u := max a t + 1
  have ha : a ∈ Ioo l u := ⟨by unfold l; linarith [min_le_left a t],
    by unfold u; linarith [le_max_left a t]⟩
  have ht : t ∈ Icc l u := ⟨by unfold l; linarith [min_le_right a t],
    by unfold u; linarith [le_max_right a t]⟩
  obtain ⟨s,_,hs⟩ := isCompact_Icc.exists_isMaxOn
    ⟨a,Ioo_subset_Icc_self ha⟩ hk.continuousOn
  have hl (r : ℝ) (hr : r ∈ Ioo l u) :
      LipschitzOnWith (⟨k s,hk0 s⟩ : ℝ≥0) (f r) univ := by
    apply LipschitzWith.lipschitzOnWith
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    exact (lip r x y).trans (mul_le_mul_of_nonneg_right
      (hs (Ioo_subset_Icc_self hr)) (norm_nonneg _))
  exact ODE_solution_unique_of_mem_Icc hl ha
    (fun s _ => (hy.2 s).continuousAt.continuousWithinAt) (fun s _ => hy.2 s)
    (fun _ _ => trivial) (fun s _ => (hz.2 s).continuousAt.continuousWithinAt)
    (fun s _ => hz.2 s) (fun _ _ => trivial) (hy.1.trans hz.1.symm) ht

theorem solve (hf : Continuous (Function.uncurry f)) (hk : Continuous k)
    (hk0 : ∀ t, ‖f t 0‖ ≤ k t) (lip : ∀ t x y, ‖f t x - f t y‖ ≤ k t * ‖x-y‖)
    (a : ℝ) (p : E) : ∃! y, IVP f a p y := by
  let w := weight k a
  have hw (s : ℝ) : 0 < w s := pos k a s
  have hc : Continuous w := wc hk a
  have hn (s : ℝ) : 0 ≤ k s := (norm_nonneg _).trans (hk0 s)
  let B := BoundedContinuousFunction ℝ E
  let F := fun (x : B) t => f t (w t • x t)
  have fc (x : B) : Continuous (F x) :=
    hf.comp (continuous_id.prodMk (hc.smul x.continuous))
  let P := fun (x : B) (t : ℝ) => p + ∫ s in a..t, F x s
  have pc (x : B) : Continuous (P x) := continuous_const.add
    (continuous_iff_continuousAt.mpr fun t => (primitive_deriv (fc x) a t).continuousAt)
  have bd (x : B) (s : ℝ) : ‖F x s‖ ≤ (‖x‖+1) * (k s * w s) := by
    have h := lip s (w s • x s) 0
    rw [sub_zero, norm_smul,Real.norm_eq_abs,abs_of_pos (hw s)] at h
    calc
      _ ≤ ‖F x s - f s 0‖ + ‖f s 0‖ := norm_le_norm_sub_add _ _
      _ ≤ k s * (w s * ‖x‖) + k s * w s := by
        apply add_le_add (h.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (x.norm_coe_le_norm s) (hw s).le) (hn s)))
        exact (hk0 s).trans (le_mul_of_one_le_right (hn s) (one_le k a s))
      _ = _ := by ring
  let A := fun (x : B) (t : ℝ) => (w t)⁻¹ • P x t
  have ac (x : B) : Continuous (A x) :=
    (hc.inv₀ fun t => (hw t).ne').smul (pc x)
  have ab (x : B) (t : ℝ) : ‖A x t‖ ≤ ‖p‖ + (‖x‖+1)/2 := by
    unfold A
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hw t)),
      inv_mul_le_iff₀ (hw t)]
    apply (norm_add_le _ _).trans
    have h : ‖p‖ ≤ w t * ‖p‖ := le_mul_of_one_le_left (norm_nonneg _) (one_le ..)
    have h' := estimate hk a t (by positivity : 0 ≤ ‖x‖+1) (F x) (bd x)
    dsimp [w] at *
    linarith
  let L := fun x : B => BoundedContinuousFunction.ofNormedAddCommGroup (A x) (ac x) _ (ab x)
  have contract : ContractingWith (1/2 : ℝ≥0) L := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [dist_eq_norm,dist_eq_norm]
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro t
    change ‖A x t - A y t‖ ≤ _
    simp only [A,← smul_sub,P,add_sub_add_left_eq_sub,← intervalIntegral.integral_sub
      ((fc x).intervalIntegrable a t) ((fc y).intervalIntegrable a t),norm_smul,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hw t)),NNReal.coe_div,NNReal.coe_one,
      NNReal.coe_ofNat]
    rw [inv_mul_le_iff₀ (hw t),show w t * (1/2*‖x-y‖) = ‖x-y‖/2*w t by ring]
    apply estimate hk a t (norm_nonneg _)
    intro s
    apply (lip s _ _).trans
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (hw s)]
    have h : ‖x s - y s‖ ≤ ‖x-y‖ := (x-y).norm_coe_le_norm s
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (hw s).le)
      (hn s)).trans
    unfold w
    exact le_of_eq (by ring)
  let x := contract.fixedPoint L
  have hx : L x = x := contract.fixedPoint_isFixedPt
  have hxe (s : ℝ) : w s • x s = P x s := by
    have h : (w s)⁻¹ • P x s = x s := congrArg (fun z : B => z s) hx
    exact (congrArg (w s • ·) h).symm.trans (smul_inv_smul₀ (hw s).ne' _)
  have h : IVP f a p (P x) := by
    refine ⟨by simp [P],fun t => ?_⟩
    rw [← hxe]
    exact (primitive_deriv (fc x) a t).const_add p
  exact ⟨P x,h,fun _ hy => unique hk hn lip hy h⟩
end GlobalODE
end FixedInput
