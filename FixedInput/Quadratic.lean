module

public import FixedInput.Conjugate

/-! Integer degree bounds before the final linear change of variables. -/
@[expose] public section
noncomputable section
open GC
namespace FixedInput
variable {m d l n : ℕ} {T : Table d l}
set_option maxRecDepth 4000

def IntegralWiring (e : Acc d ≃L[ℝ] Vec m) :=
  ∀ {n : ℕ} (z : Vec n → Vec m), Rows 2 z → Rows 2 (fun t => e.symm (z t))

theorem integral_number (d : ℕ) : IntegralWiring (number (Acc d)) :=
  fun _ h => h.unnumber

theorem oscillator_rows {z : Vec n → Bank m} (h : Rows 1 z) :
    Rows 2 (fun t => Rotations.omega (m+1) (z t)) := by
  apply Rows.make
  intro i
  let a : ℤ := 2 * i.val + 1
  have he : (a:ℝ) = Rotations.freq i := by simp [a,Rotations.freq]
  apply Rows.complex
  · have ht := ((h.atIndex i).im.times a).neg.mono (by decide : 1 ≤ 2)
    simpa [he] using ht
  · have ht := ((h.atIndex i).re.times a).mono (by decide : 1 ≤ 2)
    simpa [he] using ht

theorem observation_rows {z : Vec n → Bank m} (h : Rows 1 z) :
    Rows 2 (fun t => observation (z t)) := by
  apply Rows.make
  intro i
  exact Rows.real ((h.atIndex i.succ).re.sq.sub (h.atIndex 0).re.sq)

theorem Rows.inc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Chart E]
    {x : Vec n → E} (h : Rows 1 x) : Rows 2 x :=
  fun i => (h i).mono (by decide)

theorem base_rows {p : Vec n → Vel d} (h : Rows 1 p) :
    Rows 2 (fun t => baseRate (p t)) :=
  Rows.pair h.fst.fst.inc (Rows.pair h.fst.snd.fst.inc
    (Rows.real (h.fst.snd.snd.inc.scalar.sub h.snd.fst.scalar.sq)))

theorem plane_rows {p : Vec n → Vel d} {z : Vec n → Planes d}
    (hp : Rows 1 p) (hz : Rows 1 z) :
    Rows 2 (fun t => planeRate 0 (p t) (z t)) := by
  apply Rows.make
  intro i
  have hb := hp.fst.snd.snd.scalar
  have hu := (hp.fst.fst.atIndex i).scalar
  have ha := hp.snd.snd.fst.scalar
  have hs := hp.snd.fst.scalar
  have hv := hp.snd.snd.snd.fst.atIndex i
  have h := hz.atIndex i
  apply Rows.pair
  · apply Rows.real
    exact ((ZPoly.sub (hb.neg.mul h.fst.scalar) (hu.mul h.snd.scalar)).add ha.sq).add
      (hs.mul hv.fst.scalar)
  · apply Rows.real
    have hq : ZPoly n 1 (fun t => freq 0 i ^ 2 * (p t).u i) := by
      cases i
      · simpa [freq] using ZPoly.zero (n := n) (d := 1)
      · simpa [freq] using! hu
    exact ((hb.neg.mul h.snd.scalar).add (hq.mul h.fst.scalar)).add
      (hs.mul hv.snd.scalar)

variable {e : Acc d ≃L[ℝ] Vec m} (A : Expansion m T)

theorem pilot_rows (he : IntegralWiring e) {z : Vec n → Head m d} (hz : Rows 1 z) :
    Rows 2 (fun t => frameDrift e (first d (Register d)) (z t)) :=
  Rows.pair (Rows.pair (oscillator_rows hz.fst.fst) (he _ (observation_rows hz.fst.fst)))
    hz.fst.snd.fst.inc

theorem last_rows {z : Vec n → Body m d} (hz : Rows 1 z) :
    Rows 2 (fun t => bottom (z t)) := by
  have h := hz.fst.fst.fst.fst
  have hb := h.snd.fst.snd.snd.scalar
  exact Rows.real (ZPoly.sub (hb.neg.mul hz.snd.scalar)
    (h.fst.snd.snd.atIndex (emptySlot d)).inc.scalar)

theorem drift_rows (he : IntegralWiring e) {z : Vec n → Body m d} (hz : Rows 1 z) :
    Rows 2 (fun t => drift e A 0 (z t)) := by
  have hp := hz.fst.fst.fst.fst
  have hq := pilot_rows he hp
  have hx := base_rows hp.snd
  have hplane := plane_rows hp.snd hz.fst.fst.snd
  have haux := extra_rows A hp hz.fst.fst.fst.snd hz.fst.snd
  exact Rows.pair (Rows.pair (Rows.pair (Rows.pair hq hx) hplane) haux) (last_rows hz)

end FixedInput
