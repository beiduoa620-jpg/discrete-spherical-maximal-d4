module

public import Odd4.Sieve.Harmonic

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Sieve

/-!
# Reciprocal sums over primes

Only Chebyshev's elementary upper bound for the sum of log p is used.
For the reciprocal Euler factor in the opposite direction we sift a
harmonic sum by dividing out one prime at a time.
-/

open Real

private theorem prime_band {i : ℕ} (hi : 0 < i) :
    mass ((2^(i+1) : ℕ).primesLE \ (2^i : ℕ).primesLE) ≤ 4 / (i : ℝ) := by
  let S := (2^(i+1) : ℕ).primesLE \ (2^i : ℕ).primesLE
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlow (p : ℕ) (hp : p ∈ S) :
      (2 : ℝ)^i * (i * Real.log 2) * (1 / p) ≤ Real.log p := by
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hp
    obtain ⟨_, hprime⟩ := Nat.mem_primesLE.mp h1
    have hlt : (2 : ℕ) ^ i < p := lt_of_not_ge fun h => h2 (Nat.mem_primesLE.mpr ⟨h, hprime⟩)
    have hle : (2 : ℝ) ^ i ≤ p := by exact_mod_cast hlt.le
    have hpos : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
    have hlogp := Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at hlogp
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hpos, mul_comm (Real.log p)]
    exact mul_le_mul hle hlogp (by positivity) hpos.le
  have htotal : (2 : ℝ)^i * (i * Real.log 2) * mass S ≤ Real.log 4 * ↑(2^(i+1) : ℕ) := by
    rw [mass, mul_sum]
    apply (sum_le_sum hlow).trans
    apply le_trans _ (Chebyshev.theta_le_log4_mul_x (by positivity))
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    apply sum_le_sum_of_subset_of_nonneg sdiff_subset
    intro p hp _
    exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [h4, Nat.cast_pow, Nat.cast_ofNat, pow_succ] at htotal
  apply (mul_le_mul_iff_right₀ (show 0 < (2 : ℝ) ^ i * (i * Real.log 2) by positivity)).mp
  apply htotal.trans_eq
  field_simp
  ring

theorem primes_power_bound (i : ℕ) :
    mass (2 ^ (i + 1) : ℕ).primesLE ≤ 1 + 4 * (harmonic i : ℝ) := by
  induction i with
  | zero =>
    have h : (2 : ℕ).primesLE = {2} := by decide
    rw [zero_add, pow_one, h]
    norm_num [mass]
  | succ i ih =>
    let A := (2 ^ (i + 1) : ℕ).primesLE
    let B := (2 ^ (i + 1 + 1) : ℕ).primesLE
    have hsub : B ⊆ A ∪ (B \ A) := by
      intro p hp
      by_cases h : p ∈ A
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hp, h⟩)
    apply (mass_mono hsub).trans
    apply (mass_union _ _).trans
    apply (add_le_add ih (prime_band (Nat.succ_pos i))).trans
    rw [harmonic_succ]
    push_cast
    apply le_of_eq
    ring

theorem primes_exp_le {N i : ℕ} (hi : 1 ≤ i) (hN : N ≤ 2 ^ i)
    {S : Finset ℕ} (hS : S ⊆ N.primesLE) :
    Real.exp (2 * mass S) ≤ Real.exp 10 * (i : ℝ) ^ 8 := by
  have hs : S ⊆ (2 ^ (i + 1) : ℕ).primesLE := by
    intro p hp
    obtain ⟨hpN, hp'⟩ := Nat.mem_primesLE.mp (hS hp)
    exact Nat.mem_primesLE.mpr
      ⟨hpN.trans (hN.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ i))), hp'⟩
  have hpi := (mass_mono hs).trans (primes_power_bound i)
  have hi' : 0 < (i : ℝ) := by exact_mod_cast hi
  have he : (i : ℝ)^8 = Real.exp ((8 : ℝ) * Real.log i) := by
    rw [show (8 : ℝ) = ↑(8 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hi']
  change Real.exp (2 * mass S) ≤ Real.exp 10 * (i : ℝ)^8
  rw [he, ← Real.exp_add, Real.exp_le_exp]
  linarith [harmonic_le_one_add_log i]

end Odd4.Sieve
