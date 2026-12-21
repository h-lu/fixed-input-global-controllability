module

public import FixedInput.Table

/-! The three regimes of the supremum (3.2). The strict slack on the
mean is chosen after the lattice point, not uniformly over witnesses. -/
@[expose] public section
noncomputable section
open GC GC.Test GC.Arithmetic Real
namespace FixedInput

def Good (e : ℕ) (C : ℝ) : Prop := 1 < C ∨ C = 1 ∧ Total e

theorem good_one (e : ℕ) : Good e 1 ↔ Total e := by simp [Good]

theorem Good.positive {e : ℕ} {C : ℝ} (h : Good e C) : 0 < C := by
  rcases h with h | ⟨h,_⟩ <;> linarith

namespace Table
variable {d l e : ℕ} (T : Table d l) {C : ℝ}

def Selected (e : ℕ) (k : Fin (d+1) → ℤ) := solution T.A k ∧ k T.index = prime e

theorem selected_decode {k} (h : T.Selected e k) :
    ∃ j m : ℕ, HaltsBelow e j ∧ j^2 + 1 ≤ m ∧
      k T.gain = m ∧ k T.cost = (m:ℤ) - j := by
  obtain ⟨i,j,m,hj,hm,hk,he⟩ := T.decode h.1
  have heq : i = e := prime_injective (Int.ofNat_inj.mp (hk.symm.trans h.2))
  exact ⟨j,m,heq ▸ hj,hm,he⟩

theorem budget_bound (h : ¬Good e C) : ∃ B : ℝ, ∀ j m : ℕ,
    HaltsBelow e j → j^2 + 1 ≤ m → (j:ℝ) + (C - 1) * m ≤ B := by
  rcases lt_or_eq_of_le (le_of_not_gt (fun hc => h (.inl hc))) with hc | hc
  · have hp : 0 < 1 - C := by linarith
    refine ⟨1 / (1-C),fun j m _ hm => ?_⟩
    have he : (j:ℝ)^2 + 1 ≤ m := by exact_mod_cast hm
    have hh := mul_le_mul_of_nonneg_left he hp.le
    apply le_trans (b := j - (1-C)*(j:ℝ)^2) (by linarith)
    rw [le_div_iff₀ hp]
    nlinarith [sq_nonneg ((1-C)*j - 1/2)]
  · subst C
    have hn : ¬Total e := fun ht => h (.inr ⟨rfl,ht⟩)
    unfold Total at hn
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    refine ⟨i,fun j m hj _ => ?_⟩
    have hji : j ≤ i := le_of_not_gt fun hij => hi (hj _ hij)
    simpa using (show (j:ℝ) ≤ i by exact_mod_cast hji)

theorem finite (h : ¬ Good e C) :
    ∃ B : ℝ, ∀ k, T.Selected e k → ∀ u : ℝ, u ≤ C →
      (k T.gain : ℝ)*u - k T.cost ≤ B := by
  obtain ⟨B,hB⟩ := budget_bound h
  refine ⟨B,fun k hk u hu => ?_⟩
  obtain ⟨j,m,hj,hm,hg,ht⟩ := T.selected_decode hk
  rw [hg,ht]
  push_cast
  linarith [hB j m hj hm,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg m)]

theorem high (h : Good e C) (B : ℝ) :
    ∃ k, T.Selected e k ∧ ∃ μ : ℝ, |μ| < C ∧
      period (k T.gain)*μ - period (k T.cost) - 1 > B := by
  have highC : ∃ j m : ℕ, HaltsBelow e j ∧ j^2 + 1 ≤ m ∧
      (B+1)/(2*π) < j + (C-1)*(m:ℝ) := by
    rcases h with h | ⟨rfl,ht⟩
    · obtain ⟨m,hm⟩ := exists_nat_gt ((B+1)/(2*π)/(C-1))
      have h' := (div_lt_iff₀ (sub_pos.mpr h)).mp hm
      refine ⟨0,m+1,fun i hi => (Nat.not_lt_zero _ hi).elim,by simp,?_⟩
      push_cast
      linarith
    · obtain ⟨j,hj⟩ := exists_nat_gt ((B+1)/(2*π))
      exact ⟨j,j^2+1,fun i _ => ht i,le_rfl,by simpa⟩
  obtain ⟨j,m,hj,hm,hb⟩ := highC
  obtain ⟨k,hk,he,hg,ht⟩ := T.encode hj hm
  refine ⟨k,⟨hk,he⟩,?_⟩
  have hs : period (k T.gain)*C - period (k T.cost) - 1 > B := by
    rw [hg,ht]
    unfold period
    push_cast
    linarith [(div_lt_iff₀ (by positivity : 0 < 2*π)).mp hb]
  have cont : Continuous (fun μ => period (k T.gain)*μ - period (k T.cost) - 1) := by
    fun_prop
  have hopen := (cont.continuousAt (x := C)).eventually (lt_mem_nhds hs)
  obtain ⟨μ,hμ,hlo,hhi⟩ := ((Filter.Eventually.filter_mono nhdsWithin_le_nhds hopen).and
    ((Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (lt_mem_nhds (show -C < C by linarith [h.positive]))).and
      (eventually_mem_nhdsWithin (a := C) (s := Set.Iio C)))).exists
  exact ⟨μ,abs_lt.mpr ⟨hlo,hhi⟩,hμ⟩

end Table
end FixedInput
