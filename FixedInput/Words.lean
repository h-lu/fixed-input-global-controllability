module

public import FixedInput.Statement
public import FixedInput.Semantics

/-! Explicit conversion between positive durations and strict cuts.
The arrival time is kept exactly in both directions. -/
@[expose] public section
noncomputable section
open GC Set MeasureTheory
open scoped Classical
namespace FixedInput

theorem sum_durations {ℓ : ℕ} (τ : Fin (ℓ+1) → ℝ) (h : τ 0 = 0) :
    ∑ i : Fin ℓ, (τ i.succ - τ i.castSucc) = τ (Fin.last ℓ) := by
  have h1 := Fin.sum_univ_succ τ
  have h2 := Fin.sum_univ_castSucc τ
  rw [Finset.sum_sub_distrib]
  linarith

variable {n : ℕ} {f : Paper.Field n} {C T : ℝ} {p q : Paper.State n}

/-- The same state curve works with the real sign alphabet in (1.2). -/
theorem word_iff :
    Frozen.Steers (pairField f C) p T q ↔
      ∃ (ℓ : ℕ) (σ d : Fin ℓ → ℝ) (U : ℝ → ℝ) (x : ℝ → Paper.State n),
        Paper.Word C ℓ σ d U ∧ (∑ i, d i) = T ∧
        x 0 = p ∧ x T = q ∧ Paper.Solution f U x 0 T := by
  constructor
  · rintro ⟨b,x,⟨ℓ,τ,v,h0,ht,hm,hv⟩,hx,hq,hs⟩
    let d : Fin ℓ → ℝ := fun i => τ i.succ - τ i.castSucc
    have hd : ∑ i, d i = T := (sum_durations τ h0).trans ht
    refine ⟨ℓ,fun i => level 1 (v i),d,level C ∘ b,x,?_,hd,hx,hq,hs⟩
    refine ⟨fun i => ?_,fun i => sub_pos.mpr (Fin.strictMono_iff_lt_succ.mp hm i),
      fun t => ?_,τ,h0,ht.trans hd.symm,fun i => ?_,?_⟩
    · cases h : v i <;> simp [level,h]
    · cases h : b t <;> simp [level,h]
    · simp [d]
    · intro i t hi
      rw [hd] at hi
      rw [Function.comp_apply,hv i t hi]
      cases h : v i <;> simp [level,h]
  · rintro ⟨ℓ,σ,d,U,x,⟨_,hd,hu,τ,h0,ht,hstep,hw⟩,hT,hx,hq,ha,hf⟩
    let b (t : ℝ) := decide (U t = C)
    have he (t : ℝ) : level C (b t) = U t := by
      unfold b level
      by_cases h : U t = C
      · simp [h]
      · simpa [h] using ((hu t).resolve_right h).symm
    refine ⟨b,x,⟨ℓ,τ,fun i => decide (C * σ i = C),h0,ht.trans hT,?_,?_⟩,hx,hq,ha,?_⟩
    · apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      rw [hstep]
      exact lt_add_of_pos_right _ (hd i)
    · intro i t hi
      unfold b
      rw [hw i t (by rwa [hT])]
    · simpa only [pairField,he] using hf

theorem controls_paper (f : Paper.Field n) (C : ℝ) :
    Controls f C ↔ Paper.GCAt f C := by
  constructor
  · intro h p q
    obtain ⟨T,_,ht⟩ := h p q
    obtain ⟨ℓ,σ,d,u,x,hw,rfl,hx,hq,hf⟩ := word_iff.mp ht
    exact ⟨ℓ,σ,d,u,x,hw,hx,hq,hf⟩
  · intro h p q
    obtain ⟨ℓ,σ,d,u,x,hw,hx,hq,hf⟩ := h p q
    exact ⟨_,Finset.sum_nonneg (fun i _ => (hw.2.1 i).le),
      word_iff.mpr ⟨ℓ,σ,d,u,x,hw,rfl,hx,hq,hf⟩⟩

theorem empty_word {d : Fin 0 → ℝ} {x : ℝ → Paper.State n}
    (hp : x 0 = p) (hq : x (∑ i, d i) = q) : p = q := by
  simpa [hp] using hq

end FixedInput
