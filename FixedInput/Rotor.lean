module

public import FixedInput.Plan
public import Bridge.Rotations

/-! An alternative periodic scalar actuator. A half-turn in every
plane and cyclicity make the translations realized by finite words
span the entire real space. -/
@[expose] public section
noncomputable section
open GC Set Real Filter Topology
namespace FixedInput

def Forward (w : Word ℝ) : Prop := ∀ a ∈ w, 0 ≤ a.2

theorem Forward.nil : Forward [] := by simp [Forward]

theorem Forward.one {t : ℝ} (ht : 0 ≤ t) (u : ℝ) : Forward [(u,t)] := by
  simpa [Forward]

theorem Forward.append {v w : Word ℝ} (hv : Forward v) (hw : Forward w) : Forward (v++w) :=
  fun a h => (List.mem_append.mp h).elim (hv a) (hw a)

def modulate (μ a : ℝ) (w : Word ℝ) := w.map fun z => (μ + a*z.1,z.2)

theorem Forward.modulated {w} (hw : Forward w) (μ a : ℝ) : Forward (modulate μ a w) := by
  intro z hz
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
  exact hw b hb

@[simp] theorem modulate_append (μ a : ℝ) (v w : Word ℝ) :
    modulate μ a (v++w) = modulate μ a v ++ modulate μ a w := List.map_append

theorem modulate_twice (a b : ℝ) (w : Word ℝ) :
    modulate 0 a (modulate 0 b w) = modulate 0 (a*b) w := by
  simp [modulate,Function.comp_def,mul_assoc]

namespace Rotor
open GC.Rotations

def fly (p : ℕ) (u : ℝ) (q : Rotations.Planes p) := omega p q + u • (fun _ => (1:ℂ))

def period : ℝ := π+π

theorem positive : 0 < period := add_pos pi_pos pi_pos

theorem regular (p : ℕ) : Regular (fly p) :=
  (Tower.linear (omega p)).regular (omega p).contDiff _

variable {p : ℕ}

theorem centered (μ : ℝ) : fly p μ (μ • center p) = 0 := by
  rw [fly, map_smul,← minus_omega_center,smul_neg,add_neg_cancel]

theorem rotation (q r : Rotations.Planes p) (u t : ℝ) :
    go (fly p) u t (q+r) = go (fly p) u t q + go (fly p) 0 t r := by
  have hf := regular p
  have h := hf.unique u (x := fun s => go (fly p) u s q + go (fly p) 0 s r)
    (fun s => by
      convert (hf.deriv u q s).fun_add (hf.deriv 0 r s) using 1
      simp only [fly,map_add,zero_smul,add_zero]
      abel) t
  simpa only [hf.zero] using h

theorem about (u t : ℝ) (q : Rotations.Planes p) :
    go (fly p) u t q = u • center p + go (fly p) 0 t (q-u • center p) := by
  have h := rotation (u • center p) (q-u • center p) u t
  simpa only [add_sub_cancel,(regular p).stationary (centered u)] using h

theorem half_zero (q : Rotations.Planes p) : go (fly p) 0 π q = -q := by
  apply (regular p).eq_of_segment
  rw [show fly p 0 = omega p by ext1 x; simp [fly]]
  exact Rotations.half q

theorem cycle (q : Rotations.Planes p) : go (fly p) 0 period q = q := by
  rw [period,(regular p).add,half_zero,half_zero,neg_neg]

def Kicks (q : Rotations.Planes p) : Prop :=
  ∃ w, Forward w ∧ ∀ a x, perform (fly p) (modulate 0 a w) x = x + a • q

def kicks (p : ℕ) : Submodule ℝ (Rotations.Planes p) where
  carrier := {q | Kicks q}
  zero_mem' := ⟨[],Forward.nil,fun a x => by simp [modulate,perform]⟩
  add_mem' := by
    rintro q r ⟨v,hv,he⟩ ⟨w,hw,he'⟩
    refine ⟨v++w,hv.append hw,fun a x => ?_⟩
    rw [modulate_append,perform_append,he,he',smul_add,add_assoc]
  smul_mem' := by
    rintro b q ⟨v,hv,he⟩
    refine ⟨modulate 0 b v,hv.modulated 0 b,fun a x => ?_⟩
    rw [modulate_twice,he,smul_smul]

theorem kick_center (p : ℕ) : center p ∈ kicks p := by
  have h : (2:ℝ) • center p ∈ kicks p := by
    refine ⟨[(0,π),(1,π)],(Forward.one pi_pos.le 0).append (Forward.one pi_pos.le 1),
      fun a x => ?_⟩
    simp only [modulate,List.map_cons,List.map_nil,mul_zero,mul_one,zero_add,perform,half_zero]
    rw [about,half_zero]
    module
  simpa using (kicks p).smul_mem ((2:ℝ)⁻¹) h

theorem kick_rot {q : Rotations.Planes p} (hq : q ∈ kicks p)
    {t : ℝ} (ht : t ∈ Ioo 0 period) : go (fly p) 0 t q ∈ kicks p := by
  obtain ⟨w,hw,he⟩ := hq
  refine ⟨[(0,period-t)]++w++[(0,t)],
    ((Forward.one (sub_nonneg.mpr ht.2.le) 0).append hw).append (Forward.one ht.1.le 0),
    fun a x => ?_⟩
  rw [modulate_append,perform_append,modulate_append,perform_append,he]
  simp only [modulate,List.map_cons,List.map_nil,mul_zero,zero_add,perform]
  rw [rotation,← (regular p).add,add_sub_cancel,cycle]
  have h := (regular p).unique 0 (x := fun r => a • go (fly p) 0 r q)
    (fun r => by
      simpa [fly] using! ((regular p).deriv 0 q r).const_smul a) t
  rw [(regular p).zero] at h
  rw [h]

theorem kick_omega {q : Rotations.Planes p} (hq : q ∈ kicks p) : omega p q ∈ kicks p := by
  have h := (regular p).deriv 0 q 0
  rw [(regular p).zero,fly,zero_smul,add_zero] at h
  apply (kicks p).isClosed_of_finiteDimensional.mem_of_tendsto h.tendsto_slope_zero_right
  filter_upwards [Ioo_mem_nhdsGT positive] with t ht
  simp only [zero_add,(regular p).zero]
  exact (kicks p).smul_mem _ ((kicks p).sub_mem (kick_rot hq ht) hq)

theorem all_kicks (q : Rotations.Planes p) : Kicks q := by
  apply Rotations.total (kicks p) _ (fun _ => kick_omega) q
  rw [← minus_omega_center]
  exact (kicks p).neg_mem (kick_omega (kick_center p))

end Rotor
end FixedInput
