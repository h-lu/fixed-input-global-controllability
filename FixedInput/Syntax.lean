module

public import FixedInput.Words
public import FixedInput.Encoding

/-! Validity and exhaustiveness of the rational input language.
No degree or input-affinity restriction occurs in the general problem. -/
@[expose] public section
noncomputable section
open GC GC.Target Denumerable MvPolynomial
namespace FixedInput

theorem well_formed (s : System) :
    Paper.WellFormed s ↔ valid s ∧ s.2.1 = 1 := by
  by_cases h : s.2.1 = 1
  · simp [Paper.WellFormed,valid,h]
  · simp [Paper.WellFormed,h]

theorem valid_paper (z : ℕ) : Paper.Valid z ↔ Valid z := well_formed _

private theorem input_power (u : ℝ) (s : System) (l : List ℕ)
    (h : ∀ j ∈ l, j < s.2.1) :
    factors (fun _ : Fin s.2.1 => u) l = u ^ l.length := by
  induction l with
  | nil => simp [factors]
  | cons j l ih =>
    have hj := h j List.mem_cons_self
    rw [List.length_cons,pow_succ',← ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]
    simp only [factors,List.map_cons,List.prod_cons,dite_eq_left hj]

theorem scalar_eq {s : System} (h : valid s) : scalar s = Paper.evaluate s := by
  funext u x i
  have hrow : s.2.2.getD i.val [] ∈ s.2.2 := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw [h.2.2.1]; exact i.isLt)]
    exact List.getElem_mem _
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  rw [input_power u s _ (h.2.2.2 _ hrow t ht).2.2]
  rfl

theorem success_paper {z : ℕ} (h : Valid z) : Success z ↔ Paper.Success z := by
  rw [Success,scalar_eq h.1,controls_paper]
  exact Iff.rfl

theorem rational_syntax {n : ℕ} (hn : 0 < n) (f : Paper.Field n) :
    (∃ z, Paper.Represents z f) ↔
    ∃ g : Fin n → MvPolynomial (Fin n ⊕ Fin 1) ℚ,
      ∀ u x i, f u x i = aeval (Sum.elim x (fun _ => u)) (g i) := by
  constructor
  · rintro ⟨z,l,hz,hv,rfl⟩
    have h := ((valid_paper z).mp hv).1
    rw [inputOK,hz] at h
    obtain ⟨p,hp⟩ := decode_system (n,1,l)
    rw [← scalar_eq h]
    exact ⟨p,fun u x i => hp (fun _ => u) x i⟩
  · rintro ⟨g,hg⟩
    obtain ⟨z,l,hz,hv,he⟩ := encode_system hn one_pos g
    refine ⟨z,l,hz,(valid_paper z).mpr ⟨hv,by rw [hz]⟩,?_⟩
    rw [inputOK,hz] at hv
    rw [← scalar_eq hv]
    funext u x i
    exact (he (fun _ => u) x i).trans (hg u x i).symm

namespace Encoding
variable {k : ℕ} (M : Model k) (p : RowsOf k)

theorem represents (h : Presents M p) (a : ℕ) :
    Paper.Represents (code M p a) (M.field a) := by
  have hv := code_valid M p h a
  have ho : ofNat System (code M p a) = table M p (prime a ^ 2) := ofNat_encode _
  have hs := hv.1
  rw [inputOK,ho] at hs
  exact ⟨(table M p (prime a ^ 2)).2.2,ho,(valid_paper _).mpr hv,
    (scalar_eq hs).symm.trans (table_field M p h a)⟩

end Encoding
end FixedInput
