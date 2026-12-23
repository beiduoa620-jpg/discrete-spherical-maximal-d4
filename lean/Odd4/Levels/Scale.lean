module

public import Odd4.Levels.Factors
public import Odd4.Low.Weights

/-!
# An integer scale for the power savings

Take u comparable with the 8000th root of R. For large R the inequalities
u^8000 ≤ R ≤ u^8100 suffice. The divisor bound also controls J(R), since
J(R) is exactly the divisor count of the largest power of two below R.
All fixed costs per prime can therefore be absorbed using one scale u.
-/

@[expose] public section

noncomputable section

namespace Odd4.Levels

set_option exponentiation.threshold 100000

open Finset

structure Scale (R u k : ℕ) : Prop where
  big : 16 ≤ u
  low : u ^ 8000 ≤ R
  high : R ≤ u ^ 8100
  order : 416 ≤ k
  divisor : ∀ n : ℕ, 0 < n → n ≤ R ^ 10 → n.divisors.card ^ k ≤ u

namespace Scale

variable {R u k : ℕ}

theorem positive (h : Scale R u k) : 0 < u := lt_of_lt_of_le (by decide) h.big

theorem le_radius (h : Scale R u k) : u ≤ R :=
  (Nat.le_self_pow (by decide : 8000 ≠ 0) u).trans h.low

theorem radius_pos (h : Scale R u k) : 0 < R := h.positive.trans_le h.le_radius

theorem u_one (h : Scale R u k) : 1 ≤ (u : ℝ) :=
  by exact_mod_cast (show 1 ≤ u from h.positive)

theorem u_pos (h : Scale R u k) : 0 < (u : ℝ) := Nat.cast_pos.mpr h.positive

theorem twice (h : Scale R u k) : 2 * R ≤ R ^ 10 := by
  have h₂ : 2 ≤ R := (show 2 ≤ 16 by decide).trans (h.big.trans h.le_radius)
  exact (Nat.mul_le_mul_right R h₂).trans ((sq R).symm.le.trans
    (Nat.pow_le_pow_right h.radius_pos (by decide)))

theorem tau (h : Scale R u k) {n : ℕ} (hn : 0 < n) (hr : n ≤ R ^ 10) :
    n.divisors.card ≤ u :=
  (Nat.le_self_pow (show k ≠ 0 from (lt_of_lt_of_le (by decide) h.order).ne') _).trans
    (h.divisor _ hn hr)

theorem log_cost (h : Scale R u k) : (Low.J R : ℝ) ^ 416 ≤ u := by
  have ht := h.divisor (2 ^ R.log2) (Nat.pow_pos (by decide))
    ((Nat.log2_self_le h.radius_pos.ne').trans (Nat.le_self_pow (by decide) _))
  rw [Nat.divisors_prime_pow Nat.prime_two, card_map, card_range] at ht
  exact_mod_cast ((Nat.pow_le_pow_right (Nat.succ_pos _) h.order).trans ht)

theorem per_prime (h : Scale R u k) {D q : ℕ} (s : Factors D q) (hq : 0 < q)
    (hR : q ≤ 2*R) {C : ℝ} (hc : 0 ≤ C) (hC : C ≤ (2 : ℝ)^k) :
    C ^ s.primes.card ≤ u := by
  refine (pow_le_pow_left₀ hc hC _).trans ?_
  rw [← pow_mul, Nat.mul_comm k, pow_mul]
  exact_mod_cast (Nat.pow_le_pow_left (s.count_primes hq) k).trans
    (h.divisor q hq (hR.trans h.twice))

theorem eighth (h : Scale R u k) : (u : ℝ) ^ 1000 ≤ (R : ℝ) ^ (1/8 : ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by positivity)
  rw [← pow_mul, ← Real.rpow_mul_natCast (Nat.cast_nonneg R),
    show (1/8 : ℝ) * ((8 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  exact_mod_cast h.low

/-- The fourth power of the nonconstant-branch target is covered
by eleven powers of u, since 4 · 8100 ≤ 11 · 3000. -/
theorem target (h : Scale R u k) : ((R : ℝ) ^ (1/3000 : ℝ)) ^ 4 ≤ (u : ℝ)^11 := by
  apply le_of_pow_le_pow_left₀ (by decide : 3000 ≠ 0) (by positivity)
  rw [← pow_mul, Nat.mul_comm 4, pow_mul, ← Real.rpow_mul_natCast (Nat.cast_nonneg R),
    show (1/3000 : ℝ) * ((3000 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, ← pow_mul]
  have hh := Nat.pow_le_pow_left h.high 4
  rw [← pow_mul] at hh
  exact_mod_cast hh.trans (Nat.pow_le_pow_right h.positive (by decide : 8100 * 4 ≤ 11 * 3000))

theorem target_fixed (h : Scale R u k) : (R : ℝ) ^ (1/6 : ℝ) ≤ (u : ℝ)^1350 := by
  apply le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg R),
    show (1/6 : ℝ) * ((6 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, ← pow_mul]
  exact_mod_cast h.high

theorem root_exists (R : ℕ) : ∃ u : ℕ, u ^ 8000 ≤ R ∧ R < (u+1)^8000 := by
  have hs : ∃ n : ℕ, R < n ^ 8000 :=
    ⟨R+1, (Nat.lt_succ_self R).trans_le (Nat.le_self_pow (by decide) _)⟩
  have h := Nat.find_spec hs
  have h₀ : Nat.find hs ≠ 0 := by
    intro e
    rw [e, zero_pow (by decide : 8000 ≠ 0)] at h
    exact (Nat.not_lt_zero _) h
  obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero h₀
  rw [hu] at h
  exact ⟨u, le_of_not_gt (Nat.find_min hs (by rw [hu]; exact Nat.lt_succ_self _)), h⟩

theorem eventually (k L : ℕ) (hk : 416 ≤ k) :
    ∃ R₀ : ℕ, ∀ R ≥ R₀, ∃ u ≥ L, Scale R u k := by
  obtain ⟨C,hC⟩ := Odd4.divisor_bound (k*81001)
  let N := max (max (max C L) 16) (2 ^ 8000)
  refine ⟨N^8000, fun R hR ↦ ?_⟩
  obtain ⟨u,hl,hu⟩ := root_exists R
  have hn : N ≤ u := by
    have ht := (Nat.pow_le_pow_iff_left (by decide : 8000 ≠ 0)).mp (hR.trans hu.le)
    have hn' : N ≠ u+1 := fun e ↦ (not_lt_of_ge hR) (by rw [e]; exact hu)
    omega
  have hmax := max_le_iff.mp hn
  have h1 := max_le_iff.mp hmax.1
  have h2 := max_le_iff.mp h1.1
  have hp : 0 < u := lt_of_lt_of_le (by decide) h1.2
  have ht : R ≤ u ^ 8100 := by
    refine hu.le.trans ((Nat.pow_le_pow_left (show u + 1 ≤ 2 * u by omega) 8000).trans ?_)
    rw [mul_pow, show 8100 = 100 + 8000 by rfl, pow_add]
    exact Nat.mul_le_mul_right _ (hmax.2.trans (Nat.le_self_pow (by decide) _))
  refine ⟨u,h2.2,h1.2,hl,ht,hk,fun n hn hr ↦ ?_⟩
  apply (Nat.pow_le_pow_iff_left (by decide : 81001 ≠ 0)).mp
  rw [← pow_mul]
  refine (hC n hn).trans ?_
  have h₁ := Nat.mul_le_mul h2.1 (hr.trans (Nat.pow_le_pow_left ht 10))
  rw [← pow_mul, ← pow_succ'] at h₁
  exact h₁

end Scale

end Odd4.Levels
