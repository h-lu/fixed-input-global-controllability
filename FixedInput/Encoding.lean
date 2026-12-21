module

public import FixedInput.Model
public import Bridge.Include

/-! A table for (1.3). Its only variable cell is the first numerator
of row r. The inverse reads that cell, then membership is decided by
reconstructing and comparing the whole table. -/
@[expose] public section
noncomputable section
open GC GC.Target Denumerable
namespace FixedInput
namespace Encoding

abbrev RowsOf (k : ℕ) := Fin (k+1) → List ZTerm
variable {k : ℕ} (M : Model k) (p : RowsOf k)

def Presents (M : Model k) (p : RowsOf k) :=
  (∀ i, rowOK (k+1) 2 (p i)) ∧ ∀ x i, Target.eval x (p i) = M.fixed x i

theorem present (M : Model k) : ∃ p, Presents M p := by
  choose p hp he using fun i => Target.normalize (of_form (M.degree i))
  exact ⟨p,hp,fun x i => he i x⟩

def rows (b : ℕ) : Drift :=
  List.ofFn fun i => if i = M.r then ((b:ℤ),[M.i.val,M.j.val]) :: p i else p i

def table (b : ℕ) : System := embed k (rows M p b)

def code (a : ℕ) := Encodable.encode (table M p (prime a ^ 2))

theorem rows_prim : Primrec (rows M p) := by
  unfold rows
  apply Primrec.list_ofFn
  intro i
  by_cases h : i = M.r <;> simp only [h,ite_true,ite_false] <;> fun_prop

theorem computable : Computable (code M p) := by
  have hp : Primrec (fun z : ℕ => z ^ 2) := by fun_prop
  exact (Primrec.encode.comp ((embed_prim k).comp ((rows_prim M p).comp hp))).to_comp.comp
    prime_computable

theorem rows_valid (h : Presents M p) (b : ℕ) : validDrift (k+1) (rows M p b) := by
  refine ⟨List.length_ofFn,?_⟩
  intro z hz t ht
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
  split at ht
  · rcases List.mem_cons.mp ht with rfl | ht
    · simp [Nat.le_of_lt_succ M.i.isLt,Nat.le_of_lt_succ M.j.isLt]
    · exact h.1 i t ht
  · exact h.1 i t ht

theorem code_valid (h : Presents M p) (a : ℕ) : Valid (code M p a) := by
  let b := prime a ^ 2
  let z := Encodable.encode (rows M p b)
  have hz : driftOK (k+1) z := by rw [driftOK,show z = Encodable.encode (rows M p b) from rfl,ofNat_encode]; exact rows_valid M p h b
  have hv := include_valid hz
  rw [includeCode,show z = Encodable.encode (rows M p b) from rfl,ofNat_encode] at hv
  refine ⟨hv,?_⟩
  rw [code,ofNat_encode]
  rfl

theorem rows_field (h : Presents M p) (a : ℕ) :
    Target.drift (k+1) (rows M p (prime a ^ 2)) = M.member a := by
  funext x i
  unfold Target.drift rows
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt),List.getElem_ofFn]
  have hi := h.2 x i
  unfold Target.eval at hi
  by_cases hr : i = M.r
  · subst i
    simp [Model.member,hi,Target.value,factors,Nat.le_of_lt_succ M.i.isLt,
      Nat.le_of_lt_succ M.j.isLt]
    ring
  · simp [hr,Model.member,hi]

theorem table_field (h : Presents M p) (a : ℕ) :
    scalar (table M p (prime a ^ 2)) = M.field a := by
  funext u x
  apply (embed_field (k := k) (rows M p (prime a ^ 2)) (fun _ => u) x).trans
  rw [rows_field M p h]
  rfl

theorem code_success (h : Presents M p) (a : ℕ) :
    Success (code M p a) ↔ Controls (M.field a) 1 := by
  rw [Success,code,ofNat_encode,table_field M p h]
  exact Iff.rfl

def read (z : ℕ) : ℕ :=
  ((((ofNat System z).2.2.getD M.r.val []).getD 0 (0,1,[],[])).1).natAbs

def decode (z : ℕ) := Nat.count Nat.Prime (Nat.sqrt (read M z))

theorem decode_prim : Primrec (decode M) := by
  apply count_pr.comp
  apply Primrec.nat_sqrt.comp
  unfold read
  fun_prop

theorem read_code (a : ℕ) : read M (code M p a) = prime a ^ 2 := by
  rw [read,code,ofNat_encode]
  have he {X : Type} (g : Fin (k+1) → X) (d : X) :
      (List.ofFn g).getD M.r.val d = g M.r := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact M.r.isLt),
      List.getElem_ofFn]
    rfl
  simp only [table,embed,rows,he,ite_true,List.map_cons,List.cons_append]
  exact Int.natAbs_natCast _

theorem inverse : Function.LeftInverse (decode M) (code M p) := by
  intro a
  rw [decode,read_code,Nat.sqrt_eq',count_prime]

def InFamily (z : ℕ) := ∃ a, code M p a = z

theorem decidable_family : ComputablePred (InFamily M p) := by
  have heq : ComputablePred (fun z : ℕ × ℕ => z.1 = z.2) :=
    (Primrec.eq.comp Primrec.fst Primrec.snd).computablePred
  refine ComputablePred.computable_of_manyOneReducible
    ⟨_,((computable M p).comp (decode_prim M).to_comp).pair Computable.id,?_⟩ heq
  intro z
  change InFamily M p z ↔ code M p (decode M z) = z
  constructor
  · rintro ⟨a,rfl⟩
    rw [inverse M p a]
  · exact fun h => ⟨_,h⟩

end Encoding
end FixedInput
