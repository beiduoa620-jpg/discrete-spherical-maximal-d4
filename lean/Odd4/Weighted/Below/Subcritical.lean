module

public import Odd4.Weighted.Below.Sharp

/-!
# Failure of weak type below two

For every family containing all odd squared radii the point mass has
finite tests with arbitrarily large weak `p`-mass when `0 < p < 2`.
-/

@[expose] public section

namespace Odd4

open Finset Weighted.Below

/-- Finite-set obstruction to a weak type bound at any exponent below two.
The input is the point mass, whose `p`th power sum is one for positive `p`. -/
theorem delta_subcritical {A : ℕ → Prop} (hA : ∀ n : ℕ, Odd n → A n)
    {p : ℝ} (hp : 0 < p) (hp₂ : p < 2) (C : ℝ) (hC : 0 ≤ C) :
    ∃ (t : ℝ) (E : Finset Point), 0 < t ∧ (∀ x ∈ E, t < maximal A delta x) ∧
      C * (∑' y, ‖delta y‖^p) < t^p * E.card := by
  have hgap : 0 < 2-p := sub_pos.mpr hp₂
  have hbase : 0 ≤ C * (1536 : ℝ)^p := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt ((C * (1536 : ℝ)^p)^((2-p)⁻¹))
  have hN₀ : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hbig : C * (1536 : ℝ)^p < (N : ℝ)^(2-p : ℝ) := by
    have h := Real.rpow_lt_rpow (by positivity) hN hgap
    rwa [Real.rpow_inv_rpow hbase hgap.ne'] at h
  refine ⟨1 / (1536 * (N : ℝ)),block 0 N,by positivity,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,_,_,hxa,hcard⟩ := block_witness hx
    rw [pow_zero,one_mul] at hxa hcard
    calc
      _ < 1 / ((sphere a).card : ℝ) := by
        apply one_div_lt_one_div_of_lt (card_sphere_pos _)
        exact lt_of_le_of_lt (show ((sphere a).card : ℝ) ≤ 768 * (N : ℝ)
          by exact_mod_cast hcard) (by linarith)
      _ = ‖avg a delta x‖ := (norm_avg_delta hxa).symm
      _ ≤ _ := le_ciSup (bdd_avg_norm A delta_summable_sq x) ⟨a,hA a ha⟩
  · rw [delta_tsum hp,mul_one]
    have ht : C < (1 / (1536 * (N : ℝ)))^p * (N : ℝ)^2 := by
      rw [Real.rpow_sub hN₀, Real.rpow_two,lt_div_iff₀ (by positivity)] at hbig
      rw [Real.div_rpow (by norm_num) (by positivity),Real.one_rpow,
        Real.mul_rpow (by norm_num) hN₀.le,div_mul_eq_mul_div,one_mul,
        lt_div_iff₀ (by positivity),← mul_assoc]
      exact hbig
    exact lt_of_lt_of_le ht (mul_le_mul_of_nonneg_left
      (by exact_mod_cast block_card 0 (Nat.cast_pos.mp hN₀)) (by positivity))

end Odd4
