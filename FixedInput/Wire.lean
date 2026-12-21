module

public import FixedInput.Quadratic

/-! An integral change of basis puts the single input in the final
coordinate. Integer degree bounds are preserved in both directions. -/
@[expose] public section
noncomputable section
open GC
namespace FixedInput
namespace Wire

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Chart E]
  [FiniteDimensional ℝ E] {k n r : ℕ}

omit [FiniteDimensional ℝ E] in
theorem order (j : Key E) : ∃ k, ∃ o : Key E ≃ Fin (k+1), o j = Fin.last k := by
  have hp := Fintype.card_pos_iff.mpr (show Nonempty (Key E) from ⟨j⟩)
  let k := Fintype.card (Key E) - 1
  let a := Fintype.equivFinOfCardEq (show Fintype.card (Key E) = k+1 by omega)
  exact ⟨k,a.trans (Equiv.swap (a j) (Fin.last k)),Equiv.swap_apply_left ..⟩

def orderMap (o : Key E ≃ Fin n) : E ≃L[ℝ] Vec n :=
  (flat.trans (LinearEquiv.funCongrLeft ℝ ℝ o.symm)).toContinuousLinearEquiv

theorem order_apply (o : Key E ≃ Fin n) (x : E) (j : Key E) :
    orderMap o x (o j) = flat x j := by
  change flat x (o.symm (o j)) = _
  rw [o.symm_apply_apply]

theorem order_inv (o : Key E ≃ Fin n) (x : Vec n) (j : Key E) :
    flat ((orderMap o).symm x) j = x (o j) := by
  rw [← order_apply o,ContinuousLinearEquiv.apply_symm_apply]

def last (k : ℕ) : Vec (k+1) := Pi.single (Fin.last k) 1

@[simp] theorem last_at (k : ℕ) : last k (Fin.last k) = 1 := by simp [last]

theorem last_off {i : Fin (k+1)} (h : i ≠ Fin.last k) : last k i = 0 := by
  simp [last,Pi.single_eq_of_ne h]

def remove (v : Vec (k+1)) (hv : v (Fin.last k) = 1) :
    Vec (k+1) ≃L[ℝ] Vec (k+1) := by
  let a := v-last k
  have ha : a (Fin.last k) = 0 := by simp [a,hv]
  let L : Vec (k+1) ≃ₗ[ℝ] Vec (k+1) :=
    { toFun := fun x => x - x (Fin.last k) • a
      invFun := fun x => x + x (Fin.last k) • a
      map_add' := by intros; simp only [Pi.add_apply,add_smul]; abel
      map_smul' := by intros; simp [smul_sub,smul_smul]
      left_inv := by
        intro x
        simp only [Pi.sub_apply,Pi.smul_apply,ha,smul_zero,sub_zero,sub_add_cancel]
      right_inv := by
        intro x
        simp only [Pi.add_apply,Pi.smul_apply,ha,smul_zero,add_zero,add_sub_cancel_right] }
  exact L.toContinuousLinearEquiv

theorem remove_apply {v : Vec (k+1)} (h : v (Fin.last k) = 1) (x : Vec (k+1)) :
    remove v h x = x - x (Fin.last k) • (v-last k) := rfl

theorem remove_inv {v : Vec (k+1)} (h : v (Fin.last k) = 1) (x : Vec (k+1)) :
    (remove v h).symm x = x + x (Fin.last k) • (v-last k) := rfl

structure Order (u : E) (k : ℕ) where
  perm : Key E ≃ Fin (k+1)
  pivot : orderMap perm u (Fin.last k) = 1
  integral : ∀ j : Key E, flat u j = 0 ∨ flat u j = 1

namespace Order
variable {u : E} (o : Order u k)

def transform := (orderMap o.perm).trans (remove _ o.pivot)

theorem input : o.transform u = last k := by
  change remove _ o.pivot (orderMap o.perm u) = _
  rw [remove_apply,o.pivot,one_smul,sub_sub_cancel]

theorem off {i : Key E} (hi : flat u i = 0) : o.perm i ≠ Fin.last k := by
  intro he
  have h := order_apply o.perm u i
  rw [he,o.pivot,hi] at h
  exact one_ne_zero h

theorem away {i : Key E} (hi : flat u i = 0) (x : E) :
    o.transform x (o.perm i) = flat x i := by
  change remove _ o.pivot (orderMap o.perm x) (o.perm i) = _
  rw [remove_apply,Pi.sub_apply,Pi.smul_apply,Pi.sub_apply,order_apply,order_apply,hi,
    last_off (o.off hi),sub_zero,smul_zero,sub_zero]

theorem away_inv {i : Key E} (hi : flat u i = 0) (x : Vec (k+1)) :
    flat (o.transform.symm x) i = x (o.perm i) := by
  rw [← o.away hi,ContinuousLinearEquiv.apply_symm_apply]

theorem other_int (j : Fin (k+1)) :
    ∃ b : ℤ, (b:ℝ) = (orderMap o.perm u - last k) j := by
  obtain ⟨i,rfl⟩ := o.perm.surjective j
  rw [Pi.sub_apply,order_apply]
  by_cases h : o.perm i = Fin.last k
  · have he := order_apply o.perm u i
    rw [h,o.pivot] at he
    exact ⟨0,by rw [h,last_at,← he]; simp⟩
  rw [last_off h,sub_zero]
  rcases o.integral i with hi|hi
  · exact ⟨0,by simp [hi]⟩
  · exact ⟨1,by simp [hi]⟩

theorem correction (j : Fin (k+1)) {x : Vec n → ℝ} (hx : ZPoly n r x) :
    ZPoly n r (fun t => (x t • (orderMap o.perm u-last k)) j) := by
  obtain ⟨b,hb⟩ := o.other_int j
  simpa only [Pi.smul_apply,smul_eq_mul,← hb,mul_comm] using hx.times b

theorem inverse_rows : Rows 1 (o.transform.symm : Vec (k+1) → E) := by
  intro i
  change ZPoly _ _ (fun x => flat ((orderMap o.perm).symm ((remove _ o.pivot).symm x)) i)
  simp only [order_inv,remove_inv,Pi.add_apply]
  exact (Poly.var (o.perm i)).add (o.correction _ (Poly.var _))

theorem direct_rows {f : Vec n → E} (hf : Rows r f) (i : Fin (k+1)) :
    ZPoly n r (fun x => o.transform (f x) i) := by
  have hz (j : Fin (k+1)) : ZPoly n r (fun t => orderMap o.perm (f t) j) :=
    hf (o.perm.symm j)
  change ZPoly _ _ (fun x => remove _ o.pivot (orderMap o.perm (f x)) i)
  simp only [remove_apply,Pi.sub_apply]
  exact ZPoly.sub (hz i) (o.correction i (hz _))

end Order
end Wire
end FixedInput
