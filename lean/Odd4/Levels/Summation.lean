module

public import Odd4.Levels.Blocks
public import Odd4.Large.Transfer

/-!
# Summing over the large denominators

The estimate q > R / J(R)² lets us use a constant weight in the final
Cauchy–Schwarz inequality. There are at most 2R denominators in all. On the
exceptional denominators the full finite energy bound costs 16, and their
cardinality supplies the saving that is missing from the block estimate.
-/

@[expose] public section

noncomputable section

namespace Odd4.Levels

open Finset Odd4.Large

variable {q R u k : ℕ} {E : Finset Point} {n : Point → ℕ}
  {f : Point → ℂ} {M A : ℝ} {W : Low.Weights}

def budget (u j : ℕ) (M : ℝ) (B : Finset ℕ) (q : ℕ) : ℝ :=
  M ^ 2 / (u : ℝ)^j + if q ∈ B then 16 * M ^ 2 else 0

theorem Scale.budget_sum (h : Scale R u k) (j : ℕ) (B : Finset ℕ) (hb : B.card * u ^ (j + 1) ≤ R) (M : ℝ) :
    (∑ q ∈ denominators R, budget u j M B q) ≤ 3 * R * (M ^ 2 / (u : ℝ)^j) := by
  have hu := h.u_pos
  have h₁ : ((denominators R).card : ℝ) ≤ 2*R := by exact_mod_cast denominator_card R
  have h₂ : (((denominators R).filter fun q ↦ q ∈ B).card : ℝ) ≤ B.card := by
    exact Nat.cast_le.mpr (card_le_card fun _ hq ↦ (mem_filter.mp hq).2)
  have h₃ : (B.card : ℝ) * 16 ≤ R / (u : ℝ)^j := by
    rw [le_div_iff₀ (by positivity)]
    have h16 : (16 : ℝ) ≤ u := by exact_mod_cast h.big
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h16
      (Nat.cast_nonneg B.card)) (by positivity : 0 ≤ (u : ℝ)^j)).trans ?_
    rw [mul_assoc, ← pow_succ']
    exact_mod_cast hb
  unfold budget
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right h₁ (by positivity))
    (mul_le_mul_of_nonneg_right h₂ (by positivity))).trans ?_
  rw [← mul_assoc (B.card : ℝ)]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _))).trans_eq
    (by ring)

theorem Scale.transfer_factor (h : Scale R u k) (hA : 0 ≤ A) (hq : q ∈ denominators R) :
    (transferCost A * (Low.J R : ℝ) ^ 24 / q) ^ 2 ≤
      (transferCost A * (Low.J R : ℝ) ^ 26 / R) ^ 2 := by
  have hp : 0 < (q : ℝ) := Nat.cast_pos.mpr (denominator_pos hq)
  have hr : 0 < (R : ℝ) := Nat.cast_pos.mpr h.radius_pos
  have ht := transferCost_nonneg hA
  have he : (R : ℝ) ≤ q * (Low.J R : ℝ)^2 :=
    by exact_mod_cast (cut_lt_mul (mem_Ioc.mp hq).1).le
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [div_le_div_iff₀ hp hr]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)

theorem Scale.loss (h : Scale R u k) (hc : (6 * transferCost A ^ 2)^8 ≤ u) :
    (6 * transferCost A ^ 2 * (Low.J R : ℝ)^52)^4 ≤ u := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.cast_nonneg u)
  rw [← pow_mul,mul_pow, ← pow_mul, sq (u : ℝ)]
  exact mul_le_mul hc h.log_cost (by positivity) (Nat.cast_nonneg u)

theorem Scale.polynomial_cost (h : Scale R u k) (hc : (6 * transferCost A ^ 2)^8 ≤ u) :
    (6 * transferCost A ^ 2 * (Low.J R : ℝ)^52) * (R : ℝ) ^ (1/3000 : ℝ) ≤
      (u : ℝ) ^ 3 := by
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  rw [mul_pow, ← pow_mul]
  exact (mul_le_mul (h.loss hc) h.target (by positivity) (by positivity)).trans_eq
    (pow_succ' (u : ℝ) 11).symm

theorem Scale.constant_cost (h : Scale R u k) (hc : (6 * transferCost A ^ 2)^8 ≤ u) :
    (6 * transferCost A ^ 2 * (Low.J R : ℝ)^52) * (R : ℝ) ^ (1/6 : ℝ) ≤
      (u : ℝ) ^ 1400 := by
  have he : 6 * transferCost A ^ 2 * (Low.J R : ℝ)^52 ≤ u :=
    le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
      ((h.loss hc).trans (le_self_pow₀ h.u_one (by decide)))
  refine (mul_le_mul he h.target_fixed (by positivity) (by positivity)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ h.u_one (by decide)

/-- If each good denominator saves u^j in energy, it is enough that
the proportion of exceptional denominators be at most u^(-j-1). -/
theorem Scale.sum_blocks (h : Scale R u k) (hW : Low.WeightLaws W A) (hR : 64 ≤ R)
    {j : ℕ} {t : ℝ} (ht : 0 < t)
    (hc : (6 * transferCost A ^ 2 * (Low.J R : ℝ)^52) * t ≤ (u : ℝ)^j)
    (hE : ∀ x ∈ E, Recovery.InBox R x)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ R^2 ≤ n x ∧ n x ≤ 4*R^2)
    (hf : (∑ y ∈ pad R, ‖f y‖ ^ 2) ≤ M ^ 2)
    (B : Finset ℕ) (hb : B.card * u ^ (j + 1) ≤ R)
    (hg : ∀ (q : ℕ) [NeZero q], q ∈ denominators R → q ∉ B →
      BlockBound R q E n f (M ^ 2 / (u : ℝ)^j)) :
    (∑ x ∈ E, ‖Low.T W R (n x) f x‖ ^ 2) ≤ M ^ 2 / t := by
  have hA : 0 ≤ A := zero_le_one.trans hW.one_le
  have hr : 0 < (R : ℝ) := Nat.cast_pos.mpr h.radius_pos
  have hu := h.u_pos
  let K := budget u j M B
  have hK (q : ℕ) [NeZero q] (hq : q ∈ denominators R) : BlockBound R q E n f (K q) := by
    by_cases hm : q ∈ B
    · intro X hx hx' I hi hi' g hg'
      simp only [K, budget, ite_eq_left hm]
      exact (full_block hf X hx hx' I hi hi' g hg').trans (le_add_of_nonneg_left (by positivity))
    · simpa only [K, budget, ite_eq_right hm, add_zero] using hg q hq hm
  let w := (transferCost A * (Low.J R : ℝ)^26 / R) ^ 2
  have hq (q : ℕ) (hq : q ∈ denominators R) :
      (∑ x ∈ E, ‖Low.D W R q (n x) f x‖ ^ 2) ≤ w * K q := by
    let : NeZero q := ⟨(denominator_pos hq).ne'⟩
    exact (transfer hW hR (mem_Ioc.mp hq).1 (mem_Ioc.mp hq).2 hE hn (hK q hq)).trans
      (mul_le_mul_of_nonneg_right (h.transfer_factor hA hq) (hK q hq).nonneg)
  have hsum : (∑ q ∈ denominators R, ∑ x ∈ E, ‖Low.D W R q (n x) f x‖ ^ 2) ≤
      w * (3 * R * (M ^ 2 / (u : ℝ)^j)) := by
    refine (sum_le_sum hq).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (h.budget_sum j B hb M) (sq_nonneg _)
  calc
    _ ≤ ∑ x ∈ E, ((denominators R).card : ℝ) *
          ∑ q ∈ denominators R, ‖Low.D W R q (n x) f x‖ ^ 2 :=
      sum_le_sum fun x _ ↦ Finite.norm_sum_sq_le _ (fun q ↦ Low.D W R q (n x) f x)
    _ ≤ (2 * R : ℝ) * (w * (3 * R * (M ^ 2 / (u : ℝ)^j))) := by
      rw [← mul_sum, sum_comm]
      exact mul_le_mul (by exact_mod_cast denominator_card R) hsum
        (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    _ = (M ^ 2 / (u : ℝ)^j) * (6 * transferCost A ^ 2 * (Low.J R : ℝ)^52) := by
      unfold w
      field_simp
      ring
    _ ≤ _ := by
      rw [le_div_iff₀ ht,mul_assoc]
      exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq (by field_simp)

end Odd4.Levels
