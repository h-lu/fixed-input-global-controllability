module

public import FixedInput.Jet

/-! Exact integration over free rotations via two elementary quadratic
identities. This avoids any averaging assumption. -/
@[expose] public section
noncomputable section
open GC Rotations Real
namespace FixedInput
open Rotor

theorem equal_rates {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : ℝ → E} {v : ℝ → E}
    (hx : ∀ t, HasDerivAt x (v t) t) (hy : ∀ t, HasDerivAt y (v t) t) (t s : ℝ) :
    x t - x s = y t - y s := by
  have h (u : ℝ) : HasDerivAt (x-y) 0 u := by simpa using (hx u).sub (hy u)
  have hu := is_const_of_deriv_eq_zero (fun u => (h u).differentiableAt)
    (fun u => (h u).deriv) t s
  simp only [Pi.sub_apply] at hu
  calc
    _ = (x t-y t) - (x s-y s) + (y t-y s) := by abel
    _ = _ := by rw [hu,sub_self,zero_add]

namespace Rotor
variable {m p : ℕ}

def mass (q : Rotations.Planes p) (i : Fin p) := ((q i).re^2 + (q i).im^2)/2

def amend (q : Rotations.Planes p) (i : Fin p) := (q i).re*(q i).im / (2*freq i)

theorem parts {q : ℝ → Rotations.Planes p} {t : ℝ}
    (h : HasDerivAt q (omega p (q t)) t) (i : Fin p) :
    HasDerivAt (fun r => (q r i).re) (-freq i * (q t i).im) t ∧
    HasDerivAt (fun r => (q r i).im) (freq i * (q t i).re) t := by
  have h' := hasDerivAt_pi.mp h i
  constructor
  · simpa [Function.comp_def] using! Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h'
  · simpa [Function.comp_def] using! Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h'

theorem fixed_mass {q : ℝ → Rotations.Planes p}
    (h : ∀ s, HasDerivAt q (omega p (q s)) s) (i : Fin p) (t : ℝ) :
    mass (q t) i = mass (q 0) i := by
  have hd (s : ℝ) : HasDerivAt (fun z => mass (q z) i) 0 s := by
    obtain ⟨hr,hi⟩ := parts (h s) i
    convert ((hr.pow 2).add (hi.pow 2)).div_const 2 using 1
    · rfl
    norm_num
    ring
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0

theorem amend_rate {q : ℝ → Rotations.Planes p}
    (h : ∀ s, HasDerivAt q (omega p (q s)) s) (i : Fin p) (t : ℝ) :
    HasDerivAt (fun s => amend (q s) i) ((q t i).re^2 - mass (q 0) i) t := by
  obtain ⟨hr,hi⟩ := parts (h t) i
  rw [← fixed_mass h i t]
  convert (hr.mul hi).div_const (2*freq i) using 1
  · rfl
  have hp := freq_pos i
  unfold mass
  field_simp
  ring

def output (q : Bank m) : Vec m := fun i => period * (mass q i.succ - mass q 0)

theorem output_surj (v : Vec m) : ∃ q : Bank m, output q = v := by
  have hp := positive
  let b := ‖v‖ / period
  let w : Fin (m+1) → ℝ := Fin.cons b (fun i => b + v i / period)
  have hw (i : Fin (m+1)) : 0 ≤ w i := by
    cases i using Fin.cases with
    | zero => simp [w,b]; positivity
    | succ i =>
      simp only [w,Fin.cons_succ,b,← add_div]
      apply div_nonneg _ hp.le
      have h := norm_le_pi_norm v i
      rw [Real.norm_eq_abs] at h
      linarith [(abs_le.mp h).1]
  let q : Bank m := fun i => ↑(√(2*w i))
  have hq (i : Fin (m+1)) : mass q i = w i := by
    simp only [mass,q,Complex.ofReal_re,Complex.ofReal_im,sq_sqrt (mul_nonneg
      (by norm_num : (0:ℝ) ≤ 2) (hw i))]
    ring
  refine ⟨q,?_⟩
  ext i
  simp only [output,hq,w,Fin.cons_succ,Fin.cons_zero]
  field_simp
  ring

variable {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  (e : N ≃L[ℝ] Vec m)

theorem cycle_jet (q : Bank m) (b : N) :
    go (jet e) 0 period (q,b) = (q,b + e.symm (output q)) := by
  let x := fun t => go (jet e) 0 t (q,b)
  let y := fun t => (x t).1
  have h₀ : x 0 = (q,b) := (jet_regular e).zero _ _
  have hy : y period = q := ((jet_proj e) 0 period (q,b)).trans (cycle q)
  have hq : y 0 = q := congrArg Prod.fst h₀
  have hv (s : ℝ) : HasDerivAt y (omega (m+1) (y s)) s := by
    have h := hasDerivWithinAt_univ.mp
      (deriv_fst (hasDerivWithinAt_univ.mpr ((jet_regular e).deriv 0 (q,b) s)))
    simpa only [jet,fly,zero_smul,add_zero,y,x] using h
  refine Prod.ext hy (e.injective ?_)
  ext i
  let a := fun s => e (x s).2 i
  have da (s : ℝ) : HasDerivAt a (observation (y s) i) s := by
    have h := hasDerivWithinAt_univ.mp
      (deriv_snd (hasDerivWithinAt_univ.mpr ((jet_regular e).deriv 0 (q,b) s)))
    have h' := e.hasFDerivAt.comp_hasDerivAt s h
    simpa [a,x,y,jet,Function.comp_def] using hasDerivAt_pi.mp h' i
  let c := mass q i.succ - mass q 0
  let v := fun s => amend (y s) i.succ - amend (y s) 0 + s*c
  have dv (s : ℝ) : HasDerivAt v (observation (y s) i) s := by
    convert ((amend_rate hv i.succ s).sub (amend_rate hv 0 s)).add
      ((hasDerivAt_id' s).mul_const c) using 1
    rw [hq]
    unfold observation c
    ring
  have he := equal_rates da dv period 0
  simp only [a,v,hy,hq,h₀,zero_mul,add_zero,add_sub_cancel_left] at he
  simp only [map_add,e.apply_symm_apply,Pi.add_apply,output]
  exact (sub_eq_iff_eq_add'.mp he)

end Rotor
end FixedInput
