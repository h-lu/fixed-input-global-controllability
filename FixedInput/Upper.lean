module

public import FixedInput.Slices

/-! Uniform certificates on compact boxes, with a primitive recursive
syntactic check on every listed amplitude. -/
@[expose] public section
noncomputable section
open GC GC.Target GC.Cert GC.Boxes GC.Arithmetic Denumerable Set Function
namespace FixedInput.Upper
variable {n m k : ℕ}

def constant (m : ℕ) (b : Bool) : List Aff :=
  List.replicate m (if b then Fr.nat 1 else Fr.neg (Fr.nat 1), [])

def allowed (m : ℕ) (c : FamilyCode) : Prop :=
  ∀ a ∈ c.2, a.1 = constant m true ∨ a.1 = constant m false

def make (m : ℕ) (s : Fin k → Bool) (d : RatDur n k) : Script :=
  List.ofFn fun i => (constant m (s i),d.1 i,List.ofFn fun j => d.2 j i)

theorem make_allowed (m j : ℕ) (s : Fin k → Bool) (d : RatDur n k) :
    allowed m (j,make m s d) := by
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  cases s i <;> simp_all

theorem amp_value (b : Bool) (w : Vec n) (i : Fin m) :
    lin ((constant m b).getD i.val (Fr.nat 0,[])) w = level 1 b := by
  cases b <;> simp [constant, List.getD_eq_getElem?_getD,
    i.isLt, lin,level]

theorem play_make (s : Fin k → Bool) (d : RatDur n k) (w : Vec n) :
    play m (make m s d) w = List.ofFn (fixed s (times (realDur d) w)) := by
  rw [play,make,List.map_ofFn]
  congr 1
  funext i
  apply Prod.ext
  · exact funext fun j => amp_value (s i) w j
  · simp [letter,lin,fixed,times,realDur,Pi.map,Finset.sum_apply]

theorem readRun {p q : Vec n} {F : Vec m → Vec n → Vec n} {w : Vec n} {j : ℕ}
    {c : Script} (hc : allowed m (j,c)) (hr : Run F p (play m c w) q) :
    ∃ v, Run (two F) p v q := by
  induction c generalizing p with
  | nil =>
    cases hr
    exact ⟨[],.nil _⟩
  | cons a c ih =>
    obtain ⟨hd,x,hs,hw⟩ := hr.split
    obtain ⟨v,hv⟩ := ih (fun z hz => hc z (List.mem_cons_of_mem _ hz)) hw
    have he : ∃ b, a.1 = constant m b :=
      (hc a List.mem_cons_self).elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
    obtain ⟨b,hb⟩ := he
    have e : (letter m w a).1 = amps m b := by
      funext i
      change lin (a.1.getD _ _) w = _
      rw [hb]
      exact amp_value b w i
    change Segment (F (letter m w a).1) _ _ _ at hs
    rw [e] at hs
    exact ⟨_,.cons (u := b) hd hs hv⟩

def test (s : System) (j d : ℕ) : Prop :=
  ordinaryTest s j d ∧ Uses {c | allowed s.2.1 c} d

def check (z : ℕ × ℕ × ℕ) : Prop := test (ofNat System z.1) z.2.1 z.2.2

theorem check_pr : PrimrecPred check := by
  have hf := families_pr
  unfold check test ordinaryTest Uses
  simp only [mem_ofPred_eq,allowed,constant]
  fun_prop

theorem criterion (s : System) :
    Controls (scalar s) 1 ↔ ∀ j, ∃ d, test s j d := by
  rw [controls_words (f := scalar s) (fun u => ((field_joint s).fixed _).continuous)]
  have equ (j : ℕ) : (∃ d, test s j d) ↔ Nested (fun c : {c | allowed s.2.1 c} =>
      program s (sideP s.1 j 0) (sideP s.1 j 1) c.val) := certificate_with ..
  simp_rw [equ]
  constructor
  · intro h j x _
    have hg : Global (two (field s)) := by
      intro p q
      obtain ⟨w,hw⟩ := h p q
      exact ⟨_,hw.duration_nonneg,w,rfl,hw⟩
    obtain ⟨r,k,b,d,ht⟩ := rationalTime (field_joint s) hg (side s.1 j 0 x) (side s.1 j 1 x)
    refine ⟨⟨(r,make s.2.1 b d),make_allowed s.2.1 r b d⟩,fun w hw => ?_⟩
    rw [program_iff,read_side,read_side]
    change Within _ _ _ r (make _ b d) _
    rw [Within,play_make]
    exact ht _ (take_mem hw _)
  · intro h p q
    obtain ⟨j,hj⟩ := exhaust_pair (p,q)
    obtain ⟨x,hx,hp,hq,_⟩ := realize_pair hj (u := 0) (by simp)
    obtain ⟨c,hc⟩ := h j x hx
    have hu : UniformFamily s c.val (p,q) 0 := by
      rw [family_zero]
      intro w hw
      have hh := (program_iff ..).mp (hc _ (extend_mem hw))
      rwa [read_side,read_side,hp,hq,take_extend] at hh
    obtain ⟨_,_,hr⟩ := family_hit hu
    exact readRun c.property hr

theorem valid : ComputablePred Valid :=
  ((valid_rec.comp (Primrec.ofNat System)).and (show PrimrecPred (fun e => (ofNat System e).2.1 = 1) by fun_prop)).computablePred

theorem success : Pi2 Success :=
  ⟨check,check_pr.computablePred,fun _ => criterion _⟩

theorem both : Pi2 (fun e => Valid e ∧ Success e) ∧
    Sigma2 (fun e => Valid e ∧ ¬ Success e) :=
  restricted_upper valid success

end FixedInput.Upper
