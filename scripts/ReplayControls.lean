module

public import Init

@[expose] public section

/- Two proofs with distinct closed types. The harness substitutes the
first proof for the second in a separate copy of this export. -/
namespace ReplayControls

theorem left : (0 : Nat) = 0 := rfl
theorem right : (1 : Nat) = 1 := rfl

end ReplayControls
