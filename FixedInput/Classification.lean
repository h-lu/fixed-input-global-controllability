module

public import FixedInput.Syntax
public import FixedInput.Spectrum
public import FixedInput.Upper

/-! Membership and hardness on two decidable domains. The same function
from machine indices witnesses both reductions in both domains. -/
@[expose] public section
noncomputable section
open GC GC.Arithmetic GC.Target
open scoped Classical
namespace FixedInput

theorem valid_computable : ComputablePred Paper.Valid :=
  Upper.valid.of_eq (fun z => (valid_paper z).symm)

theorem classify_domain {ok : ℕ → Prop} (h : ComputablePred ok)
    (hv : ∀ z, ok z → Valid z) {c : ℕ → ℕ} (hc : Computable c)
    (he : ∀ e, ok (c e) ∧ (Total e ↔ Success (c e))) : Paper.Classified ok := by
  have hp : (fun z => ok z ∧ Paper.Success z) = (fun z => ok z ∧ Success z) := by
    funext z
    exact propext (and_congr_right (fun hz => (success_paper (hv z hz)).symm))
  have hn : (fun z => ok z ∧ ¬Paper.Success z) = (fun z => ok z ∧ ¬Success z) := by
    funext z
    exact propext (and_congr_right (fun hz => not_congr (success_paper (hv z hz)).symm))
  rw [Paper.Classified,hp,hn]
  exact Target.classify h Upper.success (Target.hard hc he)

namespace Encoding
variable {k : ℕ} {M : Model k} {p : RowsOf k}

theorem reduction (h : Dynamics M) (hp : Presents M p) (a : ℕ) :
    Valid (code M p a) ∧ (Total a ↔ Success (code M p a)) :=
  ⟨code_valid M p hp a,(h.threshold a).trans (code_success M p hp a).symm⟩

theorem general (h : Dynamics M) (hp : Presents M p) : Paper.Classified Paper.Valid :=
  classify_domain valid_computable (fun z => (valid_paper z).mp) (computable M p)
    (fun e => ⟨(valid_paper _).mpr (code_valid M p hp e),(reduction h hp e).2⟩)

theorem restricted (h : Dynamics M) (hp : Presents M p) :
    Paper.Classified (fun z => z ∈ Set.range (code M p)) := by
  refine classify_domain (decidable_family M p) ?_ (computable M p)
    (fun e => ⟨⟨e,rfl⟩,(reduction h hp e).2⟩)
  rintro z ⟨e,rfl⟩
  exact code_valid M p hp e

theorem amplitudes (M : Model k) (e : ℕ) :
    Paper.amplitudes (Paper.member M.i M.j M.r M.g e) = M.amplitudes e := by
  ext C
  exact and_congr_right (fun _ => (controls_paper (M.field e) C).symm)

theorem family (h : Dynamics M) (hp : Presents M p) :
    Paper.Family M.i M.j M.r M.g (code M p) where
  distinct := ⟨M.ij,M.ir,M.jr⟩
  before_last := ⟨Fin.lt_last_iff_ne_last.mpr M.i_last,Fin.lt_last_iff_ne_last.mpr M.j_last,
    Fin.lt_last_iff_ne_last.mpr M.r_last⟩
  quadratic := M.degree
  at_origin := M.zero
  absent := M.absent
  computable := computable M p
  injective := (inverse M p).injective
  represents := represents M p hp
  decidable := decidable_family M p
  both := restricted h hp
  solutions := fun a u hu hb => h.complete a u ⟨hu,hb⟩
  spectrum := fun a => (amplitudes M a).trans (h.spectrum a)
  invariant := by
    intro a C hc hn
    rw [amplitudes] at hn
    exact h.invariant a C hc hn

end Encoding

theorem from_model {k : ℕ} {M : Model k} (h : Dynamics M) : Paper.Theorem_1_1 := by
  obtain ⟨p,hp⟩ := Encoding.present M
  exact ⟨valid_computable,Encoding.general h hp,k,M.i,M.j,M.r,M.g,_,Encoding.family h hp⟩

end FixedInput
