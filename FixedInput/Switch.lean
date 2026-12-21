module

public import FixedInput.Split

/-! Uniform switching on a compact family. After i cells compare both
trajectories at the common terminal time by flowing for the remaining
time with the relaxed field. Telescoping now costs only one local error
per cell, with no a priori bound on switched trajectories. -/
@[expose] public section
noncomputable section
open GC Set Metric
open scoped Pointwise
namespace FixedInput
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E → E} {C : ℝ}

theorem Regular.iter_reach (hf : Regular f) (hc : 0 < C) {u h : ℝ}
    (hu : |u| ≤ C) (hh : 0 ≤ h) (p : E) (n : ℕ) :
    Reach (pairField f C) p (n*h) ((cell f C u h)^[n] p) := by
  induction n with
  | zero => simpa using Reach.refl (pairField f C) p
  | succ n ih =>
    rw [Function.iterate_succ_apply',Nat.cast_succ,add_mul,one_mul]
    exact ih.trans (hf.cell_reach hc hu hh _)

variable [FiniteDimensional ℝ E]

theorem Regular.iter_error (hf : Regular f) {T h ε u : ℝ} (hh : 0 ≤ h)
    (he : 0 < ε) (he' : ε*T ≤ 1) {n : ℕ} (hT : n*h = T) (x : E)
    (step : ∀ s ∈ Icc (0:ℝ) T, ∀ r ∈ Icc (0:ℝ) T, ∀ y, dist y (go f u T x) ≤ 1 →
      ‖discrepancy f C (((u,s),go f u (-r) y),h)‖ ≤ ε*h) :
    dist ((cell f C u h)^[n] x) (go f u T x) ≤ ε*T := by
  let p := fun i : ℕ => (cell f C u h)^[i] x
  let r := fun i : ℕ => T - i*h
  let y := fun i => go f u (r i) (p i)
  have le (i : ℕ) (hi : i ≤ n) : (i:ℝ)*h ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hh).trans hT.le
  have mem (i : ℕ) (hi : i ≤ n) : r i ∈ Icc 0 T :=
    ⟨sub_nonneg.mpr (le i hi),sub_le_self _ (by positivity)⟩
  have aux (i : ℕ) (hi : i ≤ n) : dist (y i) (go f u T x) ≤ ε*(i*h) := by
    induction i with
    | zero => simp [y,r,p]
    | succ i ih =>
      have hi' := Nat.le_of_succ_le hi
      have ih' := ih hi'
      have a := step (r (i+1)) (mem _ hi) (r i) (mem _ hi') (y i)
        (ih'.trans ((mul_le_mul_of_nonneg_left (le i hi') he.le).trans he'))
      have b : go f u (-r i) (y i) = p i := by
        unfold y
        rw [← hf.add,neg_add_cancel,hf.zero]
      have c : r (i+1) + h = r i := by unfold r; push_cast; ring
      simp only [discrepancy,b,← hf.add,c] at a
      have d : dist (y (i+1)) (y i) ≤ ε*h := by
        rw [dist_eq_norm]
        change ‖go f u (r (i+1)) ((cell f C u h)^[i+1] x) - go f u (r i) (p i)‖ ≤ _
        rw [Function.iterate_succ_apply']
        exact a
      apply (dist_triangle _ (y i) _).trans
      apply (add_le_add d ih').trans
      push_cast
      exact le_of_eq (by ring)
  simpa [y,r,p,hT,hf.zero] using aux n le_rfl

theorem Regular.switch (hf : Regular f) (ha : JointAnalytic f) (hc : 0 < C)
    (mix : Mixing f C) {K : Type} [TopologicalSpace K] [CompactSpace K]
    {x : K → E} (hx : Continuous x) {u : K → ℝ} (hu : Continuous u)
    (hb : ∀ k, |u k| ≤ C) {T : ℝ} (hT : 0 ≤ T) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : K → E, Continuous y ∧ ∀ k,
      Reach (pairField f C) (x k) T (y k) ∧ dist (y k) (go f (u k) T (x k)) < δ := by
  let := FiniteDimensional.proper ℝ E
  let ε := min δ 1 / (T+1)
  have he : 0 < ε := by unfold ε; positivity
  have ht : ε*T < min δ 1 := by
    calc
      _ < ε*(T+1) := by linarith
      _ = _ := div_mul_cancel₀ _ (by positivity)
  let S := range (fun k => go f (u k) T (x k)) + closedBall (0:E) 1
  have hs : IsCompact S := (isCompact_range (hf.apply hu continuous_const hx)).add
    (isCompact_closedBall _ _)
  let A := Icc (-C) C ×ˢ Icc (0:ℝ) T
  have hA : IsCompact A := isCompact_Icc.prod isCompact_Icc
  let R := fun z : (ℝ × ℝ) × E => go f z.1.1 (-z.1.2) z.2
  have hr : Continuous R := hf.apply continuous_fst.fst continuous_fst.snd.neg continuous_snd
  have hall := hA.prod ((hA.prod hs).image hr)
  obtain ⟨η,hη,hη'⟩ := uniform_flat (hf.disc_diff ha C) hall
    (fun z _ => by simp [discrepancy,hf.cell_zero,hf.zero])
    (fun z _ => hf.disc_deriv ha mix z) he
  obtain ⟨n,hn⟩ := exists_nat_gt (T/η)
  have hn' : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
  let h := T/n
  have hh : 0 ≤ h := by unfold h; positivity
  have hnT : n*h = T := mul_div_cancel₀ _ hn'.ne'
  have hηh : h < η := (div_lt_iff₀ hn').mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ hη).mp hn)
  have hcont (i : ℕ) : Continuous (fun k => (cell f C (u k) h)^[i] (x k)) := by
    induction i with
    | zero => exact hx
    | succ i ih =>
      simp only [Function.iterate_succ_apply']
      exact hf.cell_cont C hu continuous_const ih
  refine ⟨_,hcont n,fun k => ⟨hnT ▸ hf.iter_reach hc (hb k) hh (x k) n,?_⟩⟩
  apply lt_of_le_of_lt _ (ht.trans_le (min_le_left ..))
  apply hf.iter_error hh he (ht.le.trans (min_le_right ..)) hnT
  intro s hs' r hr' y hy
  apply hη' _ _ h hh hηh
  have hu' := abs_le.mp (hb k)
  refine ⟨⟨hu',hs'⟩,⟨((u k,r),y),⟨⟨hu',hr'⟩,?_⟩,rfl⟩⟩
  refine ⟨_,mem_range_self k,y-go f (u k) T (x k),?_,add_sub_cancel _ _⟩
  simpa [mem_closedBall,dist_eq_norm] using hy

end FixedInput
