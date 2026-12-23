module

public import Odd4.Jacobi.Counting
public import Odd4.Jacobi.Divisors
public import Odd4.Jacobi.Even

/-!
# Jacobi's four-square formula

The sphere and divisor counts satisfy the same recurrence at each odd
prime. The initial values at squared radii 1 and 2 are finite enumerations.
-/

@[expose] public section

namespace Odd4

open Jacobi

theorem sphere_card_one : (sphere 1).card = 8 := by decide

theorem sphere_card_two : (sphere 2).card = 24 := by decide

/-- Jacobi's four-square formula for the squared radii occurring in the main theorem. -/
theorem jacobi {n : ℕ} (hn : ¬ 4 ∣ n) :
    (sphere n).card = 8 * ∑ d ∈ n.divisors, d := by
  change (sphere n).card = 8 * divisorSum n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h₁ : n = 1
    · rw [h₁, sphere_card_one]
      decide
    by_cases h₂ : n = 2
    · rw [h₂, sphere_card_two]
      decide
    obtain ⟨p, hp, hodd, m, rfl⟩ := odd_prime_factor hn h₁ h₂
    have : Fact p.Prime := ⟨hp⟩
    have hm₄ : ¬ 4 ∣ m := fun h => hn (h.trans (Nat.dvd_mul_left _ _))
    have hm₀ : 0 < m := by omega
    have hlt : m < p * m := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hm₀
    -- Both terms on the right of the recurrence involve smaller indices.
    have hsmall :
        (if p ∣ m then (sphere (m / p)).card else 0) =
          8 * (if p ∣ m then divisorSum (m / p) else 0) := by
      split
      · next h =>
          exact ih _ (lt_of_le_of_lt (Nat.div_le_self _ _) hlt)
            (fun hd => hm₄ (hd.trans (Nat.div_dvd_of_dvd h)))
      · simp
    have hr := sphere_prime_rec hodd m
    rw [hsmall, ih m hlt hm₄] at hr
    apply add_right_cancel (b := p * (8 * (if p ∣ m then divisorSum (m / p) else 0)))
    calc
      _ = (p + 1) * (8 * divisorSum m) := hr
      _ = 8 * ((p + 1) * divisorSum m) := by ring
      _ = _ := by rw [← divisorSum_prime_rec hp m]; ring

/-- The valuation reduction from the paper, with exponent `j+1 ≥ 1`. -/
theorem jacobi_two_pow_succ_mul (j : ℕ) {a : ℕ} (ha : Odd a) :
    (sphere (2 ^ (j + 1) * a)).card = 24 * ∑ d ∈ a.divisors, d := by
  have h₄ : ¬ 4 ∣ 2 * a := fun h => ha.not_two_dvd_nat (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h)
  have h₂ := divisorSum_prime_rec Nat.prime_two a
  rw [ite_eq_right ha.not_two_dvd_nat, mul_zero, add_zero] at h₂
  rw [sphere_card_two_pow_succ_mul, jacobi h₄]
  change 8 * divisorSum (2 * a) = 24 * divisorSum a
  rw [h₂]
  ring

theorem sphere_card_two_pow_succ (j : ℕ) : (sphere (2 ^ (j + 1))).card = 24 := by
  simpa [sphere_card_two] using sphere_card_two_pow_succ_mul j 1

/-- Jacobi's four-square formula at every positive squared radius. -/
theorem jacobi_all {n : ℕ} (hn : 0 < n) :
    (sphere n).card = 8 * ∑ d ∈ n.divisors with ¬ 4 ∣ d, d := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h₄ : 4 ∣ n
    · obtain ⟨m, rfl⟩ := (show 2 ∣ n from (by decide : 2 ∣ 4).trans h₄)
      have hm : 2 ∣ m := by omega
      rw [sphere_card_two_mul hm, divisors_filter_two_mul hm]
      exact ih m (by omega) (by omega)
    · rw [Finset.filter_true_of_mem, jacobi h₄]
      intro d hd h
      exact h₄ (h.trans (Nat.mem_divisors.mp hd).1)

end Odd4
