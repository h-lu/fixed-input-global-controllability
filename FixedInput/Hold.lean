module

public import FixedInput.Transport

/-! Exact solution during each height adjustment. The rescaled terminal
map is the same for every positive scale ε. -/
@[expose] public section
noncomputable section
open GC Real
namespace FixedInput
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def relax (t : ℝ) (z y : E) := exp (-t) • z + (1-exp (-t)) • y

@[simp] theorem relax_zero (z y : E) : relax 0 z y = z := by simp [relax]

theorem relax_deriv (z y : E) (t : ℝ) :
    HasDerivAt (fun s => relax s z y) (-relax t z y + y) t := by
  have he := (hasDerivAt_id' t).neg.exp
  convert (he.smul_const z).fun_add ((he.const_sub 1).smul_const y) using 1 <;> simp [relax]
  module

variable {d l : ℕ} (T : Table d l) (κ μ : ℝ)

def setup (ε : ℝ) (a : Knobs d) : Vel d :=
  ((0,0,ε^2),ε,ε*a.1,ε • a.2.1,ε*a.2.2)

def source (a : Knobs d) : Planes d :=
  fun i => (a.1^2+(a.2.1 i).1,(a.2.1 i).2)

def hold (a : Knobs d) (Z : Core d) : Core d :=
  (Z.1,relax 1 Z.2.1 (source a),relax 1 Z.2.2 (atHold T κ μ Z.1 a))

theorem hold_cont : Continuous (fun z : Knobs d × Core d => hold T κ μ z.1 z.2) := by
  have h : Continuous (fun z : Knobs d × Core d => atHold T κ μ z.2.1 z.1) :=
    (hold_continuous T κ μ).comp (continuous_snd.fst.prodMk continuous_fst)
  unfold hold relax source
  fun_prop

theorem pair_scale (x : Pos d) (v : Planes d) (ε : ℝ) :
    pairing κ x (ε • v) = ε * pairing κ x v := by
  simp only [pairing,Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem leak_scale (x : Pos d) (v : Planes d) (ε : ℝ) :
    leak κ x ε (ε • v) = ε^2 * leak κ x 1 v := by
  have hv : square (ε • v) = ε^2 * square v := by
    simp only [square,Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hh : horizontal (ε • v) = ε * horizontal v := by
    simp only [horizontal,Pi.smul_apply,Prod.smul_fst,smul_eq_mul,Finset.mul_sum]
  rw [leak,leak,hv,hh,pair_scale]
  ring

theorem core_scale (a : Knobs d) (ε : ℝ) (Z : Core d) :
    core T κ μ (setup ε a) Z =
      ε^2 • ((0 : Base d),-Z.2.1 + source a,-Z.2.2 + atHold T κ μ Z.1 a) := by
  have he : planeRate κ (setup ε a) Z.2.1 = ε^2 • (-Z.2.1 + source a) := by
    ext i <;> simp [planeRate,Vel.b,Vel.u,Vel.s,Vel.a,Vel.v,setup,source] <;> ring
  have hb : baseRate (setup ε a) = 0 := by simp [baseRate,Vel.b,Vel.u,Vel.t,Vel.s,setup]
  rw [core,he,hb]
  simp only [Prod.smul_mk,smul_zero,smul_eq_mul,rhs,Vel.s,Vel.a,Vel.v,Vel.w,
    setup,atHold,force,leak_scale]
  congr 2
  ring

theorem slow_hold (a : Knobs d) {ε : ℝ} (he : 0 < ε) (Z : Core d) :
    Segment (core T κ μ (setup ε a)) Z (1*(ε^2)⁻¹) (hold T κ μ a Z) := by
  apply Segment.unscale (by positivity : 0 < (ε^2)⁻¹)
  let f := fun t => (Z.1,relax t Z.2.1 (source a),relax t Z.2.2 (atHold T κ μ Z.1 a))
  refine ⟨zero_le_one,f,by simp [f],rfl,?_⟩
  intro t _
  simp only [core_scale,inv_smul_smul₀ (by positivity : ε^2 ≠ 0)]
  exact ((hasDerivAt_const t Z.1).prodMk ((relax_deriv ..).prodMk
    (relax_deriv ..))).hasDerivWithinAt

theorem decay_pos : 0 < 1 - exp (-1) := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))

def adjust (z y : Planes d) : Planes d := (1-exp (-1))⁻¹ • (y-exp (-1) • z)
def drop (v y : ℝ) := √((exp (-1)*v-y)/(1-exp (-1))-2)

theorem reset_exact (z y : Planes d) (v t : ℝ)
    (h : t < exp (-1)*v - 2*(1-exp (-1))) :
    hold T κ μ (0,adjust z y,drop v t) (0,z,v) = (0,y,t) := by
  have hs : source (0,adjust z y,drop v t) = adjust z y := by ext i <;> simp [source]
  have h0 : 0 ≤ (exp (-1)*v-t)/(1-exp (-1))-2 := by
    rw [sub_nonneg,le_div_iff₀ decay_pos]; linarith
  rw [hold,reset,hs]
  simp only [relax,adjust,smul_inv_smul₀ decay_pos.ne',
    smul_eq_mul,drop,sq_sqrt h0]
  have hp := decay_pos
  congr 2
  · abel
  · field_simp
    ring

end FixedInput
