module

public import Odd4.DivisorBound
public import Odd4.Recovery.Bounds

/-!
# A uniform auxiliary bound for the geometric counts

Choose an integer `P` bounding the coefficient height, the fixed constants
and the divisor counts of integers up to `R^4`. Every estimate below
records its loss as an explicit power of `P`.
-/

@[expose] public section

namespace Odd4.Geometry

open Odd4.Recovery Finset

/-- The fixed exponent used to absorb auxiliary factors into the scale. -/
def budgetExponent : ℕ := 100000

structure Budget (P R : ℕ) : Prop where
  base : 16 ≤ P
  scale : P^budgetExponent ≤ R
  divisors : ∀ n : ℤ, |n| ≤ (R : ℤ)^4 → n.natAbs.divisors.card ≤ P

theorem exists_budget :
    ∃ R₀ : ℕ, ∀ R B : ℕ, R₀ ≤ R → B^budgetExponent ≤ R →
      ∃ P : ℕ, B ≤ P ∧ Budget P R := by
  obtain ⟨C,hC⟩ := divisor_bound (budgetExponent * 5)
  refine ⟨max C (16^budgetExponent), ?_⟩
  intro R B hR hB
  obtain ⟨hc,h₁₆⟩ := max_le_iff.mp hR
  have hne : (range (R^4 + 1)).Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨m,hm,hmax⟩ := exists_max_image _ (fun n : ℕ => n.divisors.card) hne
  have hmpow : m.divisors.card ^ budgetExponent ≤ R := by
    by_cases hm₀ : m = 0
    · rw [hm₀,Nat.divisors_zero,card_empty,zero_pow (by decide : budgetExponent ≠ 0)]
      exact Nat.zero_le _
    have hmb : m ≤ R^4 := Nat.lt_succ_iff.mp (mem_range.mp hm)
    apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (Nat.zero_le R)
    rw [← pow_mul]
    exact (hC m (Nat.pos_of_ne_zero hm₀)).trans
      ((Nat.mul_le_mul hc hmb).trans (by rw [← pow_succ']))
  let P := max (max 16 B) m.divisors.card
  refine ⟨P,le_trans (le_max_right _ _) (le_max_left _ _),
    le_trans (le_max_left _ _) (le_max_left _ _),?_,?_⟩
  · unfold P
    rcases le_total (max 16 B) m.divisors.card with h | h
    · rw [max_eq_right h]
      exact hmpow
    · rw [max_eq_left h]
      rcases le_total 16 B with h | h
      · rw [max_eq_right h]
        exact hB
      · rw [max_eq_left h]
        exact h₁₆
  · intro n hn
    have hn' : n.natAbs ≤ R^4 := by
      rw [← Int.natCast_natAbs] at hn
      exact_mod_cast hn
    exact (hmax n.natAbs (mem_range.mpr (Nat.lt_succ_iff.mpr hn'))).trans (le_max_right _ _)

namespace Budget

variable {P R k : ℕ} (h : Budget P R)
include h

lemma sixteen : 16 ≤ P := h.base
lemma four : 4 ≤ P := le_trans (by decide) h.base
lemma two : 2 ≤ P := le_trans (by decide) h.base
lemma one : 1 ≤ P := le_trans (by decide) h.base
lemma pos : 0 < P := h.one
lemma oneR : 1 ≤ R := (Nat.one_le_pow _ _ h.one).trans h.scale
lemma posR : 0 < R := h.oneR

lemma pow_le (hk : k ≤ budgetExponent) : P^k ≤ R := loss_le h.one hk h.scale

lemma divisor_size {n : ℤ} (hk : k ≤ budgetExponent) (hn : Size P R k 2 n) :
    n.natAbs.divisors.card ≤ P := by
  apply h.divisors
  have hp : (P : ℤ)^k ≤ R := by exact_mod_cast h.pow_le hk
  calc
    _ ≤ (P : ℤ)^k * R^2 := hn
    _ ≤ (R : ℤ) * R^2 := mul_le_mul_of_nonneg_right hp (sq_nonneg _)
    _ = (R : ℤ)^3 := by ring
    _ ≤ (R : ℤ)^4 := pow_le_pow_right₀ (by exact_mod_cast h.oneR) (by decide)

lemma window_bound (m : ℕ) :
    (window (P^m * R)).card ≤ P^(m+1) * R := by
  have h₁ : 1 ≤ P^m * R := Nat.mul_pos (pow_pos h.pos _) h.posR
  rw [card_window,pow_succ',mul_assoc]
  exact le_trans (show 2*(P^m * R)+1 ≤ 4*(P^m*R) by omega)
    (Nat.mul_le_mul_right _ h.four)

end Budget

end Odd4.Geometry
