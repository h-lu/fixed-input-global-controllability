module

public import FixedInput.Flow

/-! Relaxed words with a common finite list of nonnegative durations.
Only amplitudes vary with the compact parameter. -/
@[expose] public section
noncomputable section
open GC Set
namespace FixedInput

abbrev Plan (K : Type) := Word (K → ℝ)

variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {K L : Type} {f : ℝ → E → E} {g : ℝ → D → D} {C : ℝ}

def perform (f : ℝ → E → E) : Word ℝ → E → E
  | [],x => x
  | (u,t) :: w,x => perform f w (go f u t x)

theorem perform_append (f : ℝ → E → E) (v w : Word ℝ) (x : E) :
    perform f (v++w) x = perform f w (perform f v x) := by
  induction v generalizing x with
  | nil => rfl
  | cons a v ih => exact ih _

namespace Plan

def atKey (w : Plan K) (k : K) : Word ℝ := w.map fun a => (a.1 k,a.2)

def act (f : ℝ → E → E) (w : Plan K) (k : K) (x : E) := perform f (atKey w k) x

def undo (f : ℝ → E → E) : Plan K → K → E → E
  | [],_,x => x
  | (u,t) :: w,k,x => go f (u k) (-t) (undo f w k x)

def bindKey (w : Plan K) (b : L → K) : Plan L := w.map fun a => (a.1 ∘ b,a.2)

@[simp] theorem act_nil (f : ℝ → E → E) (k : K) (x : E) : act f [] k x = x := rfl

@[simp] theorem act_cons (f : ℝ → E → E) (u : K → ℝ) (t : ℝ) (w : Plan K) (k : K) (x : E) :
    act f ((u,t)::w) k x = act f w k (go f (u k) t x) := rfl

@[simp] theorem act_append (f : ℝ → E → E) (v w : Plan K) (k : K) (x : E) :
    act f (v++w) k x = act f w k (act f v k x) := by
  simp only [act,atKey,List.map_append,perform_append]

@[simp] theorem act_bind (f : ℝ → E → E) (w : Plan K) (b : L → K) (k : L) (x : E) :
    act f (bindKey w b) k x = act f w (b k) x := by
  simp [act,atKey,bindKey,Function.comp_def]

theorem act_undo [FiniteDimensional ℝ E] (hf : Regular f) (w : Plan K) (k : K) (x : E) :
    act f w k (undo f w k x) = x := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [act_cons,undo,hf.cancel,ih]

theorem undo_act [FiniteDimensional ℝ E] (hf : Regular f) (w : Plan K) (k : K) (x : E) :
    undo f w k (act f w k x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => rw [act_cons,undo,ih,← hf.add,neg_add_cancel,hf.zero]

variable [TopologicalSpace K] [TopologicalSpace L] {v w : Plan K}

def Nice (C : ℝ) (w : Plan K) : Prop :=
  ∀ a ∈ w, Continuous a.1 ∧ 0 ≤ a.2 ∧ ∀ k, |a.1 k| ≤ C

theorem nil (C : ℝ) : Nice C ([] : Plan K) := by simp [Nice]

theorem one {u : K → ℝ} {t : ℝ} (hu : Continuous u) (ht : 0 ≤ t)
    (hb : ∀ k, |u k| ≤ C) : Nice C [(u,t)] := by
  simpa [Nice] using And.intro hu (And.intro ht hb)

theorem Nice.append (hv : Nice C v) (hw : Nice C w) : Nice C (v++w) :=
  fun a h => (List.mem_append.mp h).elim (hv a) (hw a)

theorem Nice.bind (hw : Nice C w) {b : L → K} (hb : Continuous b) :
    Nice C (bindKey w b) := by
  intro a h
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  exact ⟨(hw z hz).1.comp hb,(hw z hz).2.1,fun k => (hw z hz).2.2 (b k)⟩

theorem Nice.tail {a : (K → ℝ) × ℝ} (hw : Nice C (a::w)) : Nice C w :=
  fun _ h => hw _ (List.mem_cons_of_mem _ h)

variable [FiniteDimensional ℝ E]

theorem Nice.act_cont (hw : Nice C w) (hf : Regular f)
    {b : L → K} {x : L → E} (hb : Continuous b) (hx : Continuous x) :
    Continuous (fun k => act f w (b k) (x k)) := by
  induction w generalizing x with
  | nil => exact hx
  | cons a w ih =>
    exact ih hw.tail (hf.apply ((hw a List.mem_cons_self).1.comp hb)
      continuous_const hx)

theorem Nice.undo_cont (hw : Nice C w) (hf : Regular f)
    {b : L → K} {x : L → E} (hb : Continuous b) (hx : Continuous x) :
    Continuous (fun k => undo f w (b k) (x k)) := by
  induction w with
  | nil => exact hx
  | cons a w ih =>
    exact hf.apply ((hw a List.mem_cons_self).1.comp hb) continuous_const (ih hw.tail)

end Plan

def Respects (f : ℝ → E → E) (g : ℝ → D → D) (π : E → D) :=
  ∀ u t x, π (go f u t x) = go g u t (π x)

theorem Respects.act {π : E → D} (h : Respects f g π) (w : Plan K) (k : K) (x : E) :
    π (Plan.act f w k x) = Plan.act g w k (π x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => rw [Plan.act_cons,Plan.act_cons,ih,h]

theorem Respects.undo {π : E → D} (h : Respects f g π) (w : Plan K) (k : K) (x : E) :
    π (Plan.undo f w k x) = Plan.undo g w k (π x) := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [Plan.undo,Plan.undo,h,ih]

theorem respect_of_deriv [FiniteDimensional ℝ D] (hf : Regular f) (hg : Regular g)
    (π : E → D) (hd : ∀ u (x : ℝ → E) t, HasDerivAt x (f u (x t)) t →
      HasDerivAt (π ∘ x) (g u (π (x t))) t) : Respects f g π := by
  intro u t x
  have h := hg.unique u (x := fun s => π (go f u s x)) (fun s => hd u _ s (hf.deriv u x s)) t
  rwa [hf.zero,eq_comm] at h

end FixedInput
