module

public import FixedInput.Shift

/-! The auxiliary differential equations. The transposed derivative
matrix cancels all differentiated monomials in the translated height. -/
@[expose] public section
noncomputable section
open GC Finset
namespace FixedInput
variable {m d l n : ℕ} {T : Table d l}

abbrev Head (m d : ℕ) := Pilot m d (Register d)
abbrev Acc (d : ℕ) := Vel d × Register d

def sample (p : Head m d) : Signal m d := (p.1.1,p.1.2.1,p.2)

def coupling (z : Signal m d) (ρ : Register d) (j : Slot d) :=
  ∑ i, ρ i * matrix z i j

def resetRate (z : Signal m d) (η : Register d) (h : ℝ) :=
  -z.p.b*h - η (emptySlot d)

variable (A : Expansion m T)

def rack (z : Signal m d) (η : Register d) (X : Base d) (ρ : Register d)
    (j : Slot d) :=
  -z.p.b * ρ j + A.part j z + η j - lower (vars z X) η j - coupling z ρ j

def extra (p : Head m d) (X : Base d) (ρ : Register d) :=
  rack A (sample p) p.1.2.2 X ρ

theorem rack_diff :
    ContDiff ℝ 1 (fun a : Signal m d × Register d × Base d × Register d =>
      rack A a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  have hd := lower_diff d
  apply contDiff_pi.mpr
  intro j
  have hpart := (A.quality j).smooth
  have hy : ContDiff ℝ 1 (fun a : Signal m d × Register d × Base d × Register d =>
      lower (vars a.1 a.2.2.1) a.2.1 j) :=
    (contDiff_apply ℝ (fun _ => ℝ) j).comp
      (hd.comp ((contDiff_snd.snd.fst.prodMk contDiff_fst.snd.snd.snd.fst).prodMk
        contDiff_snd.fst))
  unfold rack coupling
  apply ContDiff.sub
  · apply ContDiff.sub _ hy
    unfold Signal.p Vel.b
    fun_prop
  · apply ContDiff.sum
    intro i _
    exact (by fun_prop : ContDiff ℝ 1 (fun a : Signal m d × Register d × Base d ×
      Register d => a.2.2.2 i)).mul ((matrix_diff i j).comp contDiff_fst)

theorem extra_diff :
    ContDiff ℝ 1 (fun z : Head m d × Base d × Register d => extra A z.1 z.2.1 z.2.2) := by
  let g := fun a : Head m d × Base d × Register d => (sample a.1,a.1.1.2.2,a.2)
  have hg : ContDiff ℝ 1 g := by unfold g sample; fun_prop
  have hd := (rack_diff A).comp hg
  simp only [Function.comp_def,g] at hd
  unfold extra
  exact hd

theorem rack_rows {z : Vec n → Signal m d} {η ρ : Vec n → Register d} {X : Vec n → Base d}
    (hz : Rows 1 z) (hη : Rows 1 η) (hx : Rows 1 X) (hρ : Rows 1 ρ) :
    Rows 2 (fun t => rack A (z t) (η t) (X t) (ρ t)) := by
  have hv : Rows 1 (fun t => vars (z t) (X t)) := Rows.pair hx hz.snd.snd.snd.fst
  apply Rows.make
  intro j
  apply Rows.real
  have hb := hz.snd.snd.fst.snd.snd.scalar
  have h1 : ZPoly n 2 (fun t =>
      -(z t).p.b * ρ t j + A.part j (z t) + η t j) :=
    ((hb.neg.mul (hρ.atIndex j).scalar).add ((A.quality j).polynomial z hz)).add
      ((hη.atIndex j).scalar.mono (by decide))
  apply ZPoly.sub (h1.sub ((lower_rows hv hη).atIndex j).scalar)
  unfold coupling
  exact ZPoly.sum fun i => (hρ.atIndex i).scalar.mul (matrix_z hz i j)

theorem extra_rows {z : Vec n → Head m d} {X : Vec n → Base d} {ρ : Vec n → Register d}
    (hz : Rows 1 z) (hx : Rows 1 X) (hρ : Rows 1 ρ) :
    Rows 2 (fun t => extra A (z t) (X t) (ρ t)) :=
  rack_rows A (z := fun t => sample (z t))
    (Rows.pair hz.fst.fst (Rows.pair hz.fst.snd.fst hz.snd)) hz.fst.snd.snd hx hρ

theorem coupling_sum (z : Signal m d) (ρ : Register d) (X : Base d) :
    ∑ j, coupling z ρ j * term j (vars z X) =
      ∑ i, ρ i * ∑ j, matrix z i j * term j (vars z X) := by
  simp only [coupling,sum_mul,mul_assoc,mul_sum]
  rw [sum_comm]

theorem rack_identity (z : Signal m d) (η : Register d) (X : Base d)
    (ρ : Register d) (h : ℝ) :
    resetRate z η h + (∑ i, (rack A z η X ρ i * term i (vars z X) +
        ρ i * ∑ j, matrix z i j * term j (vars z X))) =
      -z.p.b * (h + ∑ i, ρ i * term i (vars z X)) + translated T z X := by
  rw [sum_add_distrib,← coupling_sum,A.identity]
  simp only [rack,sub_mul,add_mul,sum_add_distrib,sum_sub_distrib,lower_eval,resetRate]
  have he : ∑ i, -z.p.b * ρ i * term i (vars z X) =
      -z.p.b * ∑ i, ρ i * term i (vars z X) := by simp [mul_sum,mul_assoc]
  rw [he]
  ring

theorem extra_rest (q : Bank m) (X : Base d) (ρ η : Register d) :
    extra A ((q,(0,η)),0) X ρ = release (X,0) η := by
  funext j
  simp only [extra,rack,sample,(A.quality j).vanishes,coupling,matrix_zero,mul_zero,
    sum_const_zero,sub_zero,Signal.p,Vel.b,Vel.s,vars,release,Pi.sub_apply]
  simp

theorem extra_free : Free (extra A) := by
  let f := fun a : Base d × Register d => ((a.1,(0:ℝ)),a.2)
  have hf : Continuous f := by unfold f; fun_prop
  refine ⟨_,_,(release_cont d).comp hf,(prepare_cont d).comp hf,
    fun X r => release_prepare (X,0) r,?_⟩
  intro μ t X ρ η
  change extra A ((bias m μ,(0,t • η)),0) X ρ = t • release (X,0) η
  rw [extra_rest,release,lower_smul,release,smul_sub]

end FixedInput
