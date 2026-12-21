module

public import Bridge.PR
public import Bridge.Hierarchy
public import Mathlib.NumberTheory.PrimeCounting

/-! The universal relation in §3.1. Its prime coordinate can be read
back by counting smaller primes, a primitive recursive operation. -/
@[expose] public section
noncomputable section
open GC GC.Arithmetic Nat.Partrec Code Denumerable
namespace FixedInput

def prime (e : ℕ) := Nat.nth Nat.Prime e

theorem prime_spec (e : ℕ) : Nat.Prime (prime e) := Nat.prime_nth_prime e

theorem count_prime (e : ℕ) : Nat.count Nat.Prime (prime e) = e :=
  Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime e

theorem prime_injective : Function.Injective prime :=
  Function.LeftInverse.injective count_prime

@[fun_prop] theorem prime_test : PrimrecPred Nat.Prime := by
  have h : PrimrecRel (fun m p : ℕ => ¬p % m = 0 ∨ m = 1) := by
    change PrimrecPred (fun a : ℕ × ℕ => ¬a.2 % a.1 = 0 ∨ a.1 = 1)
    fun_prop
  apply ((Primrec.nat_le.comp (Primrec.const 2) Primrec.id).and
    (h.forall_lt.comp Primrec.id Primrec.id)).of_eq
  intro p
  simp only [Nat.prime_def_lt,Nat.dvd_iff_mod_eq_zero,imp_iff_not_or,id_eq]

@[fun_prop] theorem count_pr : Primrec (Nat.count Nat.Prime) := by
  refine (Primrec.nat_rec' (h := fun (_ : ℕ) (z : ℕ × ℕ) =>
    z.2 + if Nat.Prime z.1 then 1 else 0) Primrec.id (Primrec.const 0) ?_).of_eq ?_
  · change Primrec (fun a : ℕ × ℕ × ℕ => a.2.2 + if Nat.Prime a.2.1 then 1 else 0)
    fun_prop
  intro n
  induction n with
  | zero => simp
  | succ n ih => simp [Nat.count_succ]; exact ih

theorem prime_computable : Computable prime := by
  let P := fun i p => Nat.Prime p ∧ Nat.count Nat.Prime p = i
  have h : PrimrecPred (fun z : ℕ × ℕ => P z.1 z.2) := by unfold P; fun_prop
  have he : ∀ i, ∃ p, P i p := fun i => ⟨prime i,prime_spec i,count_prime i⟩
  classical
  apply (Computable.find (P := P) h.computablePred he).of_eq
  intro i
  obtain ⟨hp,hi⟩ := Nat.find_spec (he i)
  exact (Nat.nth_count hp).symm.trans (congrArg prime hi)

/-- Includes the empty initial segment even if the program diverges on 0. -/
def HaltsBelow (e j : ℕ) := ∀ i < j, ((ofNat Code e).eval i).Dom

theorem halts_bound (e j : ℕ) :
    HaltsBelow e j ↔ ∃ t, ∀ i < j, (evaln t (ofNat Code e) i).isSome = true := by
  cases j with
  | zero => simp [HaltsBelow]
  | succ j =>
    rw [← prefix_bound]
    simp only [HaltsBelow,Prefix,Nat.lt_succ_iff]

def Triple (v : Fin 3 → ℕ) : Prop :=
  Nat.Prime (v 2) ∧ v 1 ≤ v 0 ∧ (v 0 - v 1)^2 + 1 ≤ v 0 ∧
    HaltsBelow (Nat.count Nat.Prime (v 2)) (v 0 - v 1)

theorem triple_re : REPred Triple := by
  let R := fun i a : ℕ => (evaln a.unpair.1 (ofNat Code a.unpair.2) i).isSome = true
  have hr : PrimrecRel R := by
    have hu : Primrec (fun p : ℕ × ℕ => p.2.unpair) := Primrec.unpair.comp Primrec.snd
    exact Primrec.eq.comp (Primrec.option_isSome.comp (primrec_evaln.comp
      (((Primrec.fst.comp hu).pair ((Primrec.ofNat Code).comp (Primrec.snd.comp hu))).pair
        Primrec.fst))) (Primrec.const true)
  let step := fun z : (Fin 3 → ℕ) × ℕ =>
    Nat.Prime (z.1 2) ∧ z.1 1 ≤ z.1 0 ∧ (z.1 0 - z.1 1)^2 + 1 ≤ z.1 0 ∧
      ∀ i < z.1 0 - z.1 1, R i (Nat.pair z.2 (Nat.count Nat.Prime (z.1 2)))
  have hv (i : Fin 3) : Primrec (fun z : (Fin 3 → ℕ) × ℕ => z.1 i) :=
    Primrec.fin_app.comp Primrec.fst (Primrec.const i)
  have hs : PrimrecPred step := by
    unfold step
    refine ((prime_test.comp (hv 2)).and ((Primrec.nat_le.comp (hv 1) (hv 0)).and
      ((Primrec.nat_le.comp ?_ (hv 0)).and (hr.forall_lt.comp
        (Primrec.nat_sub.comp (hv 0) (hv 1))
        (Primrec₂.natPair.comp Primrec.snd (count_pr.comp (hv 2)))))))
    exact Primrec.nat_add.comp (GC.PR.n_pow (Primrec.nat_sub.comp (hv 0) (hv 1))
      (Primrec.const 2)) (Primrec.const 1)
  obtain ⟨b,hb,eb⟩ := ComputablePred.computable_iff.mp hs.computablePred
  have hb' : Computable₂ (fun v t => b (v,t)) := hb
  refine (Partrec.rfind hb'.partrec₂).dom_re.of_eq ?_
  intro v
  rw [Nat.rfind_dom,Triple,halts_bound]
  have e (t) : (b (v,t) = true) ↔ step (v,t) := (congrFun eb (v,t)).symm.to_iff
  simp [e,step,R,exists_and_left]

end FixedInput
