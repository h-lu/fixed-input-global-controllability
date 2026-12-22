module

public import FixedInput.Table
public import Hilbert10.DPRM
public import Hilbert10.NormalForm

@[expose] public section

/- The pinned DPRM port uses ordinary Lean imports. Keep the boundary here. -/
noncomputable section
open GC GC.Test GC.Quad Sum
namespace FixedInput

theorem presented : Presented ITriple := by
  obtain ⟨m,p,hp⟩ := (Hilbert10.dioph_iff_exists_fin_mvPolynomial _).mp
    (Hilbert10.REPred.dioph triple_re)
  apply ((Presented.nonneg _).and (Presented.zero p)).ex.congr
  intro z
  constructor
  · rintro ⟨y,hpos,hy⟩
    have h1 (i) : 0 ≤ z i := hpos (inl i)
    have h2 (i) : 0 ≤ y i := hpos (inr i)
    refine ⟨fun i => (z i).toNat, funext fun i => (Int.toNat_of_nonneg (h1 i)).symm,
      (hp _).mpr ⟨fun i => (y i).toNat,?_⟩⟩
    simpa only [Int.toNat_of_nonneg (h1 _), Int.toNat_of_nonneg (h2 _)] using hy
  · rintro ⟨v,rfl,hv⟩
    obtain ⟨w,hw⟩ := (hp v).mp hv
    refine ⟨fun i => (w i : ℤ),?_,hw⟩
    rintro (i|j) <;> simp

theorem universal : ∃ d l, Nonempty (Table d l) := by
  classical
  obtain ⟨I,J,hI,hJ,F,hF,iffF⟩ := presented
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let d := 3 + Fintype.card I
  let l := Fintype.card J
  let a : Fin 3 ⊕ I ≃ Fin d :=
    (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin I)).trans finSumFinEquiv
  let b : J ≃ Fin l := Fintype.equivFin J
  let r := fun i => (a i).succ
  choose M hM using fun j => (hF j).matrix r
  let A : Family d l := fun j => M (b.symm j)
  have sol (k : Fin (d+1) → ℤ) :
      solution A k ↔ k 0 = 1 ∧ ∀ j, F j (k ∘ r) = 0 := by
    change (k 0 = 1 ∧ ∀ j, val (A j) k = 0) ↔ _
    constructor
    · rintro ⟨h0,hk⟩
      refine ⟨h0,fun j => ?_⟩
      rw [← hM j k h0]
      simpa [A] using hk (b j)
    · rintro ⟨h0,hk⟩
      exact ⟨h0,fun j => (hM (b.symm j) k h0).trans (hk _)⟩
  refine ⟨d,l,⟨A,r ∘ inl,fun z => ?_⟩⟩
  rw [iffF]
  constructor
  · rintro ⟨w,hw⟩
    let k : Fin (d+1) → ℤ := Fin.cons 1 (Sum.elim z w ∘ a.symm)
    have e : k ∘ r = Sum.elim z w := by funext i; simp [k,r]
    refine ⟨k,(sol k).mpr ⟨by simp [k],by rwa [e]⟩,?_⟩
    exact congrArg (fun f : Fin 3 ⊕ I → ℤ => f ∘ inl) e
  · rintro ⟨k,hk,rfl⟩
    refine ⟨k ∘ r ∘ inr,fun j => ?_⟩
    have e : Sum.elim (k ∘ r ∘ inl) (k ∘ r ∘ inr) = k ∘ r := by
      funext i; cases i <;> rfl
    rw [e]
    exact ((sol k).mp hk).2 j

end FixedInput
