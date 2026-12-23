module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Elementary divisor bounds

For a fixed positive integer `N`, the factor contributed by `p^k` to
the `N`th power of the divisor count is at most `p^k` when `p ≥ 2^N`.
Writing `q = k/N` gives `k+1 ≤ N*(q+1) ≤ N*2^q`, so even the small
primes cost at most the fixed factor `N^N` each.
-/

@[expose] public section

namespace Odd4

open Finset

private theorem divisor_prime_power {N p : ℕ} (hN : 0 < N) (hp : p.Prime) (k : ℕ) :
    (k+1)^N ≤ (if p < 2^N then N^N else 1) * p^k := by
  split
  · have hk : k+1 ≤ N * 2^(k/N) := (Nat.lt_mul_div_succ k hN).trans_le
      (Nat.mul_le_mul_left _ Nat.lt_two_pow_self)
    calc
      _ ≤ (N * 2^(k/N))^N := Nat.pow_le_pow_left hk _
      _ = N^N * 2^(k/N*N) := by rw [mul_pow, pow_mul]
      _ ≤ N^N * p^k := Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left hp.two_le _).trans
          (Nat.pow_le_pow_right hp.pos (Nat.div_mul_le_self _ _)))
  · next h =>
      rw [one_mul]
      calc
        (k+1)^N ≤ (2^k)^N := Nat.pow_le_pow_left Nat.lt_two_pow_self _
        _ = (2^N)^k := by rw [← pow_mul, mul_comm k N, pow_mul]
        _ ≤ p^k := Nat.pow_le_pow_left (le_of_not_gt h) _

/-- For each integer `N ≥ 0`, the `N`th power of the divisor count is at
most a constant depending only on `N` times the integer. -/
theorem divisor_bound (N : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n → n.divisors.card ^ N ≤ C*n := by
  by_cases hN : N = 0
  · exact ⟨1,fun n hn => by simpa [hN] using! hn⟩
  have hN₀ := Nat.pos_of_ne_zero hN
  refine ⟨(N^N)^(2^N), ?_⟩
  intro n hn
  have hsmall : (n.primeFactors.filter (· < 2^N)).card ≤ 2^N := by
    exact (card_le_card (show n.primeFactors.filter (· < 2^N) ⊆ range (2^N)
      from fun p hp => mem_range.mpr (mem_filter.mp hp).2)).trans (card_range _).le
  have hprod : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n :=
    Nat.prod_factorization_pow_eq_self hn.ne'
  rw [Nat.card_divisors hn.ne', ← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < 2^N then N^N else 1) * p ^ n.factorization p :=
      prod_le_prod fun p hp => divisor_prime_power hN₀ (Nat.prime_of_mem_primeFactors hp) _
    _ = (N^N)^(n.primeFactors.filter (· < 2^N)).card * n := by
      rw [Finset.prod_mul_distrib,hprod,← Finset.prod_filter,prod_const]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (pow_pos hN₀ _) hsmall)

/-- The real-exponent form of the divisor bound. -/
theorem divisor_bound_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ)^ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / ε)
  have hN₀ : 0 < N := Nat.cast_pos.mp (lt_trans (by positivity) hN)
  have hεN : 1 ≤ ε * (N : ℝ) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hε).mp hN).le
  obtain ⟨C,hC⟩ := divisor_bound N
  have hc : 1 ≤ (C : ℝ) + 1 := by simp
  refine ⟨(C : ℝ)+1,hc,?_⟩
  intro n hn
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
  apply le_of_pow_le_pow_left₀ hN₀.ne' (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]
  calc
    _ ≤ (C : ℝ) * n := by exact_mod_cast hC n hn
    _ ≤ ((C : ℝ)+1)^N * (n : ℝ)^(ε*N) :=
      mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans
          (le_self_pow₀ hc hN₀.ne'))
        (by simpa using Real.rpow_le_rpow_of_exponent_le hn₁ hεN)
        (by positivity) (by positivity)

end Odd4
