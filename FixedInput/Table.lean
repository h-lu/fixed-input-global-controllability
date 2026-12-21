module

public import FixedInput.Arithmetic
public import Bridge.ProjectionCode

/-! One *fixed* finite set of homogeneous quadratic tests. No matrix
entry changes with the program. Coordinate zero is the homogenizer. -/
@[expose] public section
noncomputable section
open GC GC.Test GC.Quad Sum
namespace FixedInput

def ITriple (z : Fin 3 → ℤ) := ∃ v : Fin 3 → ℕ, z = (fun i => (v i : ℤ)) ∧ Triple v

structure Table (d l : ℕ) where
  A : Family d l
  col : Fin 3 → Fin (d+1)
  spec : ∀ z, ITriple z ↔ ∃ k, solution A k ∧ k ∘ col = z

namespace Table
variable {d l : ℕ} (T : Table d l)

def index := T.col 2
def gain := T.col 0
def cost := T.col 1

theorem decode {k} (hk : solution T.A k) :
    ∃ e j m : ℕ, HaltsBelow e j ∧ j^2 + 1 ≤ m ∧
      k T.index = prime e ∧ k T.gain = m ∧ k T.cost = (m:ℤ) - j := by
  obtain ⟨v,hv,hp,hy,hm,hh⟩ := (T.spec _).mpr ⟨k,hk,rfl⟩
  refine ⟨_,_,_,hh,hm,?_,congrFun hv 0,?_⟩
  · rw [index,prime,Nat.nth_count hp]
    exact congrFun hv 2
  · change k (T.col 1) = _
    have eq : k (T.col 1) = v 1 := congrFun hv 1
    rw [eq,Int.ofNat_sub hy]
    ring

theorem encode {e j m : ℕ} (h : HaltsBelow e j) (hm : j^2 + 1 ≤ m) :
    ∃ k, solution T.A k ∧ k T.index = prime e ∧ k T.gain = m ∧
      k T.cost = (m:ℤ) - j := by
  have hj : j ≤ m := by nlinarith
  let v : Fin 3 → ℕ := ![m,m-j,prime e]
  have hv : Triple v := by
    change Nat.Prime (prime e) ∧ m-j ≤ m ∧ (m-(m-j))^2 + 1 ≤ m ∧
      HaltsBelow (Nat.count Nat.Prime (prime e)) (m-(m-j))
    rw [count_prime,Nat.sub_sub_self hj]
    exact ⟨prime_spec _,by omega,hm,h⟩
  obtain ⟨k,hk,he⟩ := (T.spec _).mp ⟨v,rfl,hv⟩
  exact ⟨k,hk,congrFun he 2,congrFun he 0,(congrFun he 1).trans (Int.ofNat_sub hj)⟩

end Table
end FixedInput
