module

public import FixedInput.DPRM
public import FixedInput.Classification
public import FixedInput.Consequences

@[expose] public section

/-! The 16-page v1.0.0 paper, Theorem 1.1. The theorem below has no
hypotheses. Its statement is isolated in FixedInput.Statement. -/
namespace FixedInput

theorem exists_model :
    ∃ d l, Nonempty (Table d l) ∧ ∃ k, k+1 = Size.dimension d ∧
      ∃ M : Model k, Dynamics M := by
  obtain ⟨d,l,⟨T⟩⟩ := universal
  exact ⟨d,l,⟨T⟩,model_of_table T⟩

theorem theorem_1_1 : Paper.Theorem_1_1 := by
  obtain ⟨_,_,_,_,_,_,h⟩ := exists_model
  exact from_model h

/-- Two distinct outcomes on one fixed family. Index 11 becomes
controllable with the same two signs at amplitude 2. -/
theorem threshold_checks :
    ∃ (k : ℕ) (i j r : Fin (k+1)) (g : Paper.PolynomialVector (k+1)) (c : ℕ → ℕ),
      Paper.Family i j r g c ∧ Paper.Success (c 0) ∧ ¬Paper.Success (c 11) ∧
      Paper.Trapped (Paper.member i j r g 11) 1 ∧
      Paper.GCAt (Paper.member i j r g 11) 2 := by
  obtain ⟨_,_,k,i,j,r,g,c,h⟩ := theorem_1_1
  exact ⟨k,i,j,r,g,c,h,(h.code_iff 0).mpr Paper.index_zero.1,
    mt (h.code_iff 11).mp Paper.index_eleven.1,
    h.at_one_failure Paper.index_eleven.1,h.at_two 11⟩

end FixedInput
