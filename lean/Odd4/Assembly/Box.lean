module

public import Odd4.Assembly.Decompose

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Assembly

/-!
# The estimate on one box

Only the low-denominator term applied to the full input still has to
be summed by a maximal estimate. All the other terms cost the energy
of the padded input times a summable function of the dyadic exponent.
-/

open Odd4.Recovery Odd4.Low Odd4.Large Odd4.Sieve

variable {A M K : ℝ} {R B : ℕ} {F : Point → ℝ} {n : Point → ℕ} {E : Finset Point}

theorem four_squares (a b c d : ℝ) :
    (a + (b + c) + d)^2 ≤ 4 * (a^2 + b^2 + c^2 + d^2) := by
  linarith only [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a-d),
    sq_nonneg (b-c), sq_nonneg (b-d), sq_nonneg (c-d)]

theorem point_bound (hF : ∀ y, 0 ≤ F y) (x : Point) :
    trim (n x) F x ^ 2 ≤ 4 *
      (base R n F x ^ 2 + base R n (high R (1/4) M F) x ^ 2 +
        base R n (high R (9/10) M F) x ^ 2 + remainder R n F M x ^ 2) := by
  have h : trim (n x) F x ≤ guardValue R n F M x + remainder R n F M x := by
    rw [add_comm]
    exact sub_le_iff_le_add.mp (le_max_left _ _)
  exact (pow_le_pow_left₀ (trim_nonneg _ hF _) h _).trans (four_squares ..)

theorem sum_high_base (hk : HighInputEstimate Delta.weights K)
    (hr : 64 ≤ R) {a : ℝ} (ha : 1/4 ≤ a)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ R ^ 2 ≤ n x ∧ n x < 4 * R ^ 2)
    (hM : 0 < M) (hF : ∀ y, 0 ≤ F y) (hf : ∑ y ∈ pad R, F y ^ 2 ≤ M ^ 2) :
    ∑ x ∈ E, base R n (high R a M F) x ^ 2 ≤ K ^ 2 * (rate R ^ 2 * M ^ 2) := by
  refine (high_L hk hr ha hn hM hF hf).trans ?_
  rw [← mul_assoc, ← mul_one_div K, mul_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (rate_ge _) _) (sq_nonneg _)) (sq_nonneg _)

def boxCost (A K : ℝ) := 4 * (2 * K ^ 2 + 2 * (Direction.cost A + 4))

theorem boxCost_nonneg (A K : ℝ) : 0 ≤ boxCost A K := by
  have := Direction.cost_nonneg A
  unfold boxCost
  positivity

theorem box_estimate (hW : WeightLaws Delta.weights A)
    (hk : HighInputEstimate Delta.weights K) (h : Ready A R B)
    (hE : ∀ x ∈ E, InBox R x)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ R ^ 2 ≤ n x ∧ n x < 4 * R ^ 2)
    (hM : 0 ≤ M) (hF : ∀ y, 0 ≤ F y) (hf : ∑ y ∈ pad R, F y ^ 2 ≤ M ^ 2) :
    ∑ x ∈ E, trim (n x) F x ^ 2 ≤
      4 * (∑ x ∈ E, base R n F x ^ 2) + boxCost A K * (rate R ^ 2 * M ^ 2) := by
  have hn' : ∀ x ∈ E, Admissible (n x) ∧ R ^ 2 ≤ n x ∧ n x ≤ 4 * R ^ 2 :=
    fun x hx => ⟨(hn x hx).1,(hn x hx).2.1,(hn x hx).2.2.le⟩
  rcases hM.eq_or_lt with he|hm
  · subst M
    have hz := local_avg hW h.reg.big hE hn'
      (energy_complex (fun y => ⟨hF y,le_rfl⟩) hf)
    simp only [norm_avg_real hF,zero_pow (by decide : 2 ≠ 0),mul_zero] at hz
    refine le_trans (sum_le_sum (s := E) (fun x _ =>
      pow_le_pow_left₀ (trim_nonneg (n x) hF x) (trim_le_avgR _ hF _) 2)) ?_
    refine hz.trans ?_
    simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)
  · refine (sum_le_sum (s := E) (fun x _ =>
      point_bound (R := R) (n := n) (M := M) hF x)).trans ?_
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib]
    have h1 := sum_high_base hk h.reg.big (by norm_num : (1:ℝ)/4 ≤ 1/4) hn hm hF hf
    have h2 := sum_high_base hk h.reg.big (by norm_num : (1:ℝ)/4 ≤ 9/10) hn hm hF hf
    have h3 := remainder_sum hW h hE hn' hm hF hf
    unfold boxCost
    linarith only [h1,h2,h3]


end Odd4.Assembly

