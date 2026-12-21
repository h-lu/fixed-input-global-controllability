module

public import FixedInput.Differentiate

/-! Removing the leftmost letter with neutral right padding.
Four steps reach the constant slot, one further step gives zero. -/
@[expose] public section
noncomputable section
open GC Finset
namespace FixedInput
open Glyph
variable {d n : ℕ}

def tailSlot (i : Slot d) : Slot d := tuple (i 1) (i 2) (i 3) blank

theorem term_tail (i : Slot d) (z : Letters d) :
    value (i 0) z * term (tailSlot i) z = term i z := by
  simp [tailSlot,tuple,term,Fin.prod_univ_succ,
    show value (blank : Glyph d) z = 1 from rfl]

theorem tail_four (i : Slot d) : tailSlot^[4] i = emptySlot d := by
  ext j
  fin_cases j <;> rfl

def lower (z : Letters d) (η : Register d) (j : Slot d) : ℝ :=
  ∑ i, if tailSlot i = j then
    (if i = emptySlot d then 0 else η i * value (i 0) z) else 0

theorem lower_diff (d : ℕ) :
    ContDiff ℝ 1 (fun a : Letters d × Register d => lower a.1 a.2) := by
  apply contDiff_pi.mpr
  intro j
  unfold lower
  apply ContDiff.sum
  intro i _
  split_ifs
  · exact contDiff_const
  · exact ((contDiff_apply ℝ (fun _ => ℝ) i).comp contDiff_snd).mul
      ((value_diff (i 0)).comp contDiff_fst)
  · exact contDiff_const

theorem lower_rows {z : Vec n → Letters d} {η : Vec n → Register d}
    (hz : Rows 1 z) (hη : Rows 1 η) :
    Rows 2 (fun t => lower (z t) (η t)) := by
  apply Rows.make
  intro j
  apply Rows.real
  unfold lower
  apply ZPoly.sum
  intro i
  exact ZPoly.choose _ (ZPoly.choose _ ZPoly.zero
    ((hη.atIndex i).scalar.mul (value_z hz (i 0)))) ZPoly.zero

theorem lower_eval (z : Letters d) (η : Register d) :
    (∑ j, lower z η j * term j z) = (∑ i, η i * term i z) - η (emptySlot d) := by
  simp only [lower,sum_mul]
  rw [sum_comm]
  have he (i : Slot d) :
      (∑ j, (if tailSlot i = j then
        (if i = emptySlot d then 0 else η i * value (i 0) z) else 0) * term j z)
        = η i * term i z - (if i = emptySlot d then η (emptySlot d) else 0) := by
    rw [Finset.sum_eq_single (tailSlot i)]
    · by_cases hi : i = emptySlot d
      · simp [hi]
      · simp [hi,mul_assoc,term_tail]
    · intro j _ h
      simp [Ne.symm h]
    · simp
  simp only [he,sum_sub_distrib]
  simp

theorem lower_add (z : Letters d) (x y : Register d) :
    lower z (x+y) = lower z x + lower z y := by
  funext j
  simp only [lower,Pi.add_apply,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp [add_mul]

theorem lower_smul (z : Letters d) (t : ℝ) (x : Register d) :
    lower z (t • x) = t • lower z x := by
  funext j
  simp only [lower,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp [mul_assoc]

theorem lower_support (z : Letters d) (x : Register d) (k : ℕ) (j : Slot d)
    (h : (lower z)^[k] x j ≠ 0) : ∃ i : Slot d, tailSlot^[k] i = j := by
  induction k generalizing j with
  | zero => exact ⟨j,rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply',lower] at h
    obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero h
    split_ifs at ha with ht
    · contradiction
    · obtain ⟨i,hi⟩ := ih a (left_ne_zero_of_mul ha)
      exact ⟨i,by rw [Function.iterate_succ_apply',hi,ht]⟩
    · contradiction

theorem lower_five (z : Letters d) (x : Register d) : (lower z)^[5] x = 0 := by
  funext j
  change lower z ((lower z)^[4] x) j = 0
  apply sum_eq_zero
  intro i _
  by_cases hi : i = emptySlot d
  · simp [hi]
  · have h0 : (lower z)^[4] x i = 0 := by
      by_contra h
      obtain ⟨a,rfl⟩ := lower_support z x 4 i h
      exact hi (tail_four a)
    simp [h0]

def release (z : Letters d) (x : Register d) := x - lower z x

def prepare (z : Letters d) (x : Register d) :=
  x + lower z x + (lower z)^[2] x + (lower z)^[3] x + (lower z)^[4] x

theorem release_prepare (z : Letters d) (x : Register d) :
    release z (prepare z x) = x := by
  have h : lower z ((lower z)^[4] x) = 0 := lower_five z x
  simp only [release,prepare,lower_add,h,add_zero]
  change x + lower z x + lower z (lower z x) + lower z (lower z (lower z x)) +
      lower z (lower z (lower z (lower z x))) -
    (lower z x + lower z (lower z x) + lower z (lower z (lower z x)) +
      lower z (lower z (lower z (lower z x)))) = x
  abel

theorem release_cont (d : ℕ) :
    Continuous (fun a : Letters d × Register d => release a.1 a.2) :=
  continuous_snd.sub (lower_diff d).continuous

theorem prepare_cont (d : ℕ) :
    Continuous (fun a : Letters d × Register d => prepare a.1 a.2) := by
  have h (i : ℕ) : Continuous (fun a : Letters d × Register d => (lower a.1)^[i] a.2) := by
    induction i with
    | zero => exact continuous_snd
    | succ i ih =>
      simp only [Function.iterate_succ_apply']
      exact (lower_diff d).continuous.comp (continuous_fst.prodMk ih)
  exact ((((continuous_snd.add (h 1)).add (h 2)).add (h 3)).add (h 4))

end FixedInput
