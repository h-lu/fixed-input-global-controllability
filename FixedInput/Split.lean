module

public import FixedInput.Uniform

/-! A finite two-pulse cell. In a coordinate system following the
ideal flow, its first-order error cancels. -/
@[expose] public section
noncomputable section
open GC Set Filter Topology
namespace FixedInput

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def fraction (C u : ℝ) := (1+u/C)/2

theorem fraction_mem {C u : ℝ} (hc : 0 < C) (hu : |u| ≤ C) :
    fraction C u ∈ Icc (0:ℝ) 1 := by
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  have h1 : -1 ≤ u/C := (le_div_iff₀ hc).mpr (by linarith)
  have h2 : u/C ≤ 1 := (div_le_iff₀ hc).mpr (by linarith)
  unfold fraction
  constructor <;> linarith

def Mixing (f : ℝ → E → E) (C : ℝ) : Prop :=
  ∀ u x, fraction C u • f C x + (1-fraction C u) • f (-C) x = f u x

theorem additive_mixing (f : E → E) (w : E) {C : ℝ} (hc : 0 < C) :
    Mixing (fun u x => f x + u • w) C := by
  intro u x
  have h : fraction C u * C + (1-fraction C u)*(-C) = u := by
    unfold fraction
    field_simp
    ring
  simp only [smul_add,smul_smul]
  rw [add_add_add_comm,← add_smul,← add_smul,h,add_sub_cancel,one_smul]

def cell (f : ℝ → E → E) (C u t : ℝ) (p : E) :=
  go f (-C) ((1-fraction C u)*t) (go f C (fraction C u*t) p)

variable {f : ℝ → E → E} {C : ℝ}

theorem Regular.cell_zero (hf : Regular f) (C u : ℝ) (p : E) :
    cell f C u 0 p = p := by simp [cell,hf.zero]

theorem Regular.cell_reach (hf : Regular f) (hc : 0 < C) {u t : ℝ}
    (hu : |u| ≤ C) (ht : 0 ≤ t) (p : E) :
    Reach (pairField f C) p t (cell f C u t p) := by
  obtain ⟨ha,hb⟩ := fraction_mem hc hu
  have h := Reach.single (F := pairField f C) (u := true)
    (hf.segment C (mul_nonneg ha ht) p)
  have h' := h.trans (Reach.single (u := false)
    (hf.segment (-C) (mul_nonneg (sub_nonneg.mpr hb) ht) _))
  rwa [show fraction C u * t + (1-fraction C u)*t = t by ring] at h'

variable [FiniteDimensional ℝ E]

theorem Regular.cell_cont (hf : Regular f) (C : ℝ) {K : Type} [TopologicalSpace K]
    {u t : K → ℝ} {x : K → E} (hu : Continuous u) (ht : Continuous t) (hx : Continuous x) :
    Continuous (fun k => cell f C (u k) (t k) (x k)) := by
  unfold cell fraction
  apply hf.apply continuous_const (by fun_prop)
  exact hf.apply continuous_const (by fun_prop) hx

theorem Regular.diff_apply (hf : Regular f) (ha : JointAnalytic f)
    {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {u t : D → ℝ} {x : D → E}
    (hu : ContDiff ℝ 1 u) (ht : ContDiff ℝ 1 t) (hx : ContDiff ℝ 1 x) :
    ContDiff ℝ 1 (fun k => go f (u k) (t k) (x k)) :=
  (hf.diff ha).comp ((hu.prodMk ht).prodMk hx)

theorem Regular.diff_zero (hf : Regular f) (ha : JointAnalytic f)
    (u b : ℝ) {y : ℝ → E} {z : E} (hy : HasDerivAt y z 0) :
    HasDerivAt (fun t => go f u (b*t) (y t)) (b • f u (y 0) + z) 0 := by
  let G := fun a : ℝ × E => go f u a.1 a.2
  have hG := (hf.diff_apply ha (contDiff_const (c := u)) contDiff_fst
    contDiff_snd).differentiable (by simp) (0,y 0)
  let L := fderiv ℝ G (0,y 0)
  have h (x : ℝ → ℝ × E) (d : ℝ × E) (hx : HasDerivAt x d 0)
      (hx0 : x 0 = (0,y 0)) : HasDerivAt (G ∘ x) (L d) 0 := by
    have h' : HasFDerivAt G L (x 0) := hx0.symm ▸ hG.hasFDerivAt
    exact h'.comp_hasDerivAt _ hx
  have hb : HasDerivAt (fun t => b*t) b (0:ℝ) := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul b
  have he : L (b,0) = b • f u (y 0) := by
    have hd := h _ _ (hb.prodMk (hasDerivAt_const _ (y 0))) (by simp)
    have hd' := (hf.deriv u (y 0) _).scomp 0 hb
    simpa only [mul_zero,hf.zero] using hd.unique hd'
  have he' : L (0,z) = z := by
    have hd := h _ _ ((hasDerivAt_const _ (0:ℝ)).prodMk hy) rfl
    simp only [G,Function.comp_def,hf.zero] at hd
    exact hd.unique hy
  have hd := h _ _ (hb.prodMk hy) (by simp)
  rw [show (b,z) = (b,(0:E)) + ((0:ℝ),z) by simp, map_add,he,he'] at hd
  exact hd

theorem Regular.cell_deriv (hf : Regular f) (ha : JointAnalytic f) (mix : Mixing f C)
    (u : ℝ) (p : E) :
    HasDerivAt (fun t => cell f C u t p) (f u p) 0 := by
  have h := hf.diff_zero ha C (fraction C u) (hasDerivAt_const (0:ℝ) p)
  have h' := hf.diff_zero ha (-C) (1-fraction C u) h
  simpa only [cell,mul_zero,hf.zero,add_zero,add_comm ((1-fraction C u) • _),mix u p] using h'

def discrepancy (f : ℝ → E → E) (C : ℝ) (z : ((ℝ × ℝ) × E) × ℝ) :=
  go f z.1.1.1 z.1.1.2 (cell f C z.1.1.1 z.2 z.1.2) -
    go f z.1.1.1 z.1.1.2 (go f z.1.1.1 z.2 z.1.2)

theorem Regular.disc_diff (hf : Regular f) (ha : JointAnalytic f) (C : ℝ) :
    ContDiff ℝ 1 (discrepancy f C) := by
  unfold discrepancy cell fraction
  apply ContDiff.sub
  · apply hf.diff_apply ha (by fun_prop) (by fun_prop)
    apply hf.diff_apply ha (by fun_prop) (by fun_prop)
    apply hf.diff_apply ha <;> fun_prop
  · apply hf.diff_apply ha (by fun_prop) (by fun_prop)
    apply hf.diff_apply ha <;> fun_prop

theorem Regular.disc_deriv (hf : Regular f) (ha : JointAnalytic f) (mix : Mixing f C)
    (z : (ℝ × ℝ) × E) :
    HasDerivAt (fun t => discrepancy f C (z,t)) 0 0 := by
  obtain ⟨⟨u,s⟩,p⟩ := z
  have h := hf.diff_apply ha (contDiff_const (c := u)) (contDiff_const (c := s))
    (contDiff_id (E := E) (𝕜 := ℝ))
  have h1 := ((h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
    (hf.cell_deriv ha mix u p))
  have h2 := ((h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
    (hf.deriv u p 0))
  simpa only [discrepancy,Function.comp_apply,id_eq,hf.cell_zero,hf.zero,sub_self] using h1.fun_sub h2

end FixedInput
