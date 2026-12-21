module

public import FixedInput.Lattice

/-! Discreteness at the extra frequency. An integer dividing κ could
be one. The universal representation ensures the divisor is itself prime. -/
@[expose] public section
noncomputable section
open GC GC.Test Real Finset
namespace FixedInput

variable {d l e : ℕ}

theorem prime_ge (e : ℕ) : 1 ≤ (prime e : ℝ) := by
  exact_mod_cast (prime_spec e).one_le

theorem discrete_scalar {u : ℤ} (h : |(u:ℝ) * (2*π)^2| < 1) : u = 0 := by
  by_contra hn
  have hu : (1:ℝ) ≤ |(u:ℝ)| := by exact_mod_cast Int.one_le_abs (show u ≠ 0 from hn)
  rw [abs_mul,abs_of_nonneg (sq_nonneg (2*π))] at h
  exact (not_le.mpr h) (one_le_mul_of_one_le_of_one_le hu (by nlinarith [pi_gt_three]))

theorem select_prime {T : Table d l} {x : Pos d} {δ : ℝ}
    (hδ : δ ≤ 1/4) (hpδ : 100*(prime e:ℝ)*radius x*δ ≤ 1)
    (hm : |mismatch T x| ≤ δ) (k : Fin (d+1) → ℤ)
    (hk : solution T.A k) (he : ∀ i, |main x i - period (k i)| ≤ 2*δ)
    (ht : |(prime e:ℝ)*x none - period (nearest ((prime e:ℝ)*x none))| ≤ 2*δ) :
    k T.index = prime e := by
  let p : ℝ := prime e
  let n := nearest (p*x none)
  have hR := radius_one x
  have hr : 0 ≤ δ := (abs_nonneg _).trans hm
  have hp : 1 ≤ p := prime_ge e
  have h1 := product_error hp hR hδ (le_radius x (some T.index))
    (le_radius x none) (he T.index) ht
  have h2 := product_error (p := 1) le_rfl hR hδ (le_radius x (some 0))
    (le_radius x (some 0)) (he 0) (by rw [one_mul]; exact he 0)
  have h3 : |p*mismatch T x| ≤ p*δ := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ p)]
    gcongr
  have hb : |period (k T.index)*period n - p*(period (k 0)*period (k 0))| < 1 := by
    change |period (k T.index)*period n - p*(main x T.index * x none)| ≤
      6*p*radius x*δ at h1
    change |period (k 0)*period (k 0)-1*(main x 0 * main x 0)| ≤
      6*1*radius x*δ at h2
    have h2' : |p*(period (k 0)*period (k 0)-1*(main x 0*main x 0))| ≤
        p*(6*1*radius x*δ) := by
      rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ p)]
      gcongr
    have h4 : p*δ ≤ p*radius x*δ := by
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) hR) hr
    change 100*p*radius x*δ ≤ 1 at hpδ
    unfold mismatch at h3
    rw [abs_le] at h1 h2' h3
    rw [abs_lt]
    constructor <;> linarith
  have hn : k T.index * n = (prime e : ℤ) := by
    apply sub_eq_zero.mp
    apply discrete_scalar
    rw [hk.1] at hb
    unfold period at hb
    push_cast at hb ⊢
    convert hb using 2
    unfold p
    ring
  obtain ⟨i,_,_,_,_,hi,_⟩ := T.decode hk
  rw [hi] at hn ⊢
  have hdiv : prime i ∣ prime e := by
    exact_mod_cast (show (prime i:ℤ) ∣ (prime e:ℤ) from ⟨n,hn.symm⟩)
  rw [(Nat.prime_dvd_prime_iff_eq (prime_spec i) (prime_spec e)).mp hdiv]

def precision (T : Table d l) (e : ℕ) := max (K T.A) (100*(prime e:ℝ))

theorem precision_ge (T : Table d l) (e : ℕ) : 100 ≤ precision T e :=
  (k_lower T.A).trans (le_max_left ..)

theorem recover {T : Table d l} {x : Pos d} {y δ : ℝ}
    (h0 : 0 ≤ δ) (hsmall : precision T e * radius x * δ ≤ 1)
    (h : error T (prime e) x y ≤ δ^2) :
    ∃ k, T.Selected e k ∧ ∀ i, |main x i - period (k i)| ≤ 1 := by
  have hR := radius_one x
  have hm := precision_ge T e
  have hδ : δ ≤ 1/4 := by
    have h1 : 100 ≤ precision T e * radius x :=
      hm.trans (le_mul_of_one_le_right (by linarith) hR)
    linarith [mul_le_mul_of_nonneg_right h1 h0]
  obtain ⟨hw,hq,hs,he⟩ := error_estimates h0 h
  let k := nearest ∘ main x
  have hclose (i) : |main x i - period (k i)| ≤ 2*δ := by
    simpa [main,k,freq] using he (some i)
  have hround (i) : |main x i - period (k i)| ≤ 4 / (K T.A * R (main x)) := by
    have hk := k_lower T.A
    have hr := R_lower (main x)
    apply (hclose i).trans
    rw [le_div_iff₀ (by nlinarith : 0 < K T.A * R (main x))]
    have hd : K T.A * R (main x) * δ ≤ precision T e * radius x * δ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_left ..) (R_le_radius x) (by linarith) (by linarith)) h0
    linarith
  have hk : solution T.A k := by
    refine ⟨unit_coord hδ hw (hclose 0),fun j => discrete j k ?_⟩
    have hd := round_form (A := T.A) (y := period ∘ k) hround j
    linarith [abs_sub_abs_le_abs_sub (form T.A j (period ∘ k) (period ∘ k))
      (form T.A j (main x) (main x)), hq j]
  have hp : 100*(prime e:ℝ)*radius x*δ ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by linarith : 0 ≤ radius x)) h0) hsmall
  exact ⟨k,⟨hk,select_prime hδ hp hs k hk hclose (he none)⟩,fun i => by linarith [hclose i]⟩

end FixedInput
