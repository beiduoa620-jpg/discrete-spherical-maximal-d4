module

public import Odd4.Levels.Count
public import Odd4.Levels.Statement

/-!
# From congruences to integer levels

The pair mass for a modulus contains the square of the energy of every
individual congruence class. Summing it over q separates the true integer
levels from the nonzero differences. Only the latter require a divisor count.
-/

@[expose] public section

noncomputable section

namespace Odd4.Levels

open Finset

set_option exponentiation.threshold 100000

variable {Y I : Finset Point} {R u k D : ℕ} {P : Point → ℤ} {f : Point → ℂ} {M : ℝ}

def pairMass (Y : Finset Point) (P : Point → ℤ) (f : Point → ℂ) (m : ℕ) : ℝ :=
  ∑ y ∈ Y, ‖f y‖ ^ 2 * ∑ z ∈ Y with m ∣ (P y - P z).natAbs, ‖f z‖ ^ 2

theorem pairMass_nonneg (Y : Finset Point) (P : Point → ℤ) (f : Point → ℂ) (m : ℕ) :
    0 ≤ pairMass Y P f m :=
  sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem level_le_pair {m : ℕ} (hI : I ⊆ Y)
    (hp : ∀ y ∈ I, ∀ z ∈ I, m ∣ (P y - P z).natAbs) :
    (∑ y ∈ I, ‖f y‖ ^ 2) ^ 2 ≤ pairMass Y P f m := by
  rw [sq, sum_mul]
  refine le_trans (b := ∑ y ∈ I, ‖f y‖ ^ 2 *
    ∑ z ∈ Y with m ∣ (P y - P z).natAbs, ‖f z‖ ^ 2) ?_ ?_
  · refine sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact sum_le_sum_of_subset_of_nonneg
      (fun z hz ↦ mem_filter.mpr ⟨hI hz, hp y hy z hz⟩) (fun _ _ _ ↦ sq_nonneg _)
  · exact sum_le_sum_of_subset_of_nonneg hI
      (fun _ _ _ ↦ mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _))

theorem Scale.level_small (h : Scale R u k) {m : ℕ} (hI : I ⊆ Y)
    (hp : ∀ y ∈ I, ∀ z ∈ I, m ∣ (P y - P z).natAbs)
    (hc : pairMass Y P f m * (u : ℝ)^980 ≤ M^4) :
    (∑ y ∈ I, ‖f y‖ ^ 2) ≤ (M / (u : ℝ)^245)^2 := by
  apply (sq_le_sq₀ (sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)).mp
  refine (level_le_pair hI hp).trans ?_
  rw [← pow_mul, div_pow, ← pow_mul]
  exact (le_div_iff₀ (pow_pos h.u_pos _)).mpr hc

theorem Scale.pair_sum (h : Scale R u k) (hD : 0 < D) (hD' : D ≤ R^10)
    (hP : ∀ y ∈ Y, ∀ z ∈ Y, (P y - P z).natAbs ≤ R^10)
    (hf : (∑ y ∈ Y, ‖f y‖ ^ 2) ≤ M ^ 2)
    (hl : ∀ s : ℤ, (∑ y ∈ Y with P y = s, ‖f y‖ ^ 2) ≤
      M ^ 2 / (R : ℝ) ^ (1/8 : ℝ)) :
    (∑ q ∈ denominators R, pairMass Y P f (factors D q).modulus) * (u : ℝ)^1000 ≤
      3 * R * M ^ 4 := by
  let Q := denominators R
  let agree (q : ℕ) (y z : Point) := (factors D q).modulus ∣ (P y - P z).natAbs
  let _ : ∀ q y z, Decidable (agree q y z) := fun q y z ↦
    inferInstanceAs (Decidable ((factors D q).modulus ∣ (P y - P z).natAbs))
  have hl' (s : ℤ) : (∑ y ∈ Y with P y = s, ‖f y‖ ^ 2) * (u : ℝ)^1000 ≤ M ^ 2 := by
    have hrp : 0 < (R : ℝ) := Nat.cast_pos.mpr h.radius_pos
    exact (mul_le_mul_of_nonneg_left h.eighth
      (sum_nonneg fun _ _ ↦ sq_nonneg _)).trans ((le_div_iff₀ (by positivity)).mp (hl s))
  have hpair (y : Point) (hy : y ∈ Y) (z : Point) (hz : z ∈ Y) :
      (∑ q ∈ Q, if agree q y z then ‖f z‖ ^ 2 else 0) * (u : ℝ)^1000 ≤
        (R : ℝ) * ‖f z‖ ^ 2 +
          (2 * R : ℝ) * ((if P z = P y then ‖f z‖ ^ 2 else 0) * (u : ℝ)^1000) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_right_comm]
    by_cases he : P z = P y
    · rw [ite_eq_left he]
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      have hcard : ((Q.filter (fun q ↦ agree q y z)).card : ℝ) ≤ 2 * R := by
        exact_mod_cast (card_filter_le _ _).trans (denominator_card R)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard
        (by positivity : 0 ≤ (u : ℝ)^1000)) (sq_nonneg _)).trans_eq (by ring)
    · rw [ite_eq_right he, zero_mul, mul_zero, add_zero]
      have hn : 0 < (P y - P z).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm he))
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact_mod_cast h.count_divides hD hD' hn (hP _ hy _ hz)
  have hrow (y : Point) (hy : y ∈ Y) :
      (∑ q ∈ Q, ∑ z ∈ Y with agree q y z, ‖f z‖ ^ 2) * (u : ℝ)^1000 ≤ 3 * R * M ^ 2 := by
    simp only [sum_filter]
    rw [sum_comm, sum_mul]
    refine (sum_le_sum fun z hz ↦ hpair y hy z hz).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul, ← sum_filter]
    exact (add_le_add (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (hl' (P y)) (by positivity))).trans_eq (by ring)
  unfold pairMass
  rw [sum_comm, sum_mul]
  refine le_trans (b := ∑ y ∈ Y, ‖f y‖ ^ 2 * (3 * R * M ^ 2)) ?_ ?_
  · refine sum_le_sum fun y hy ↦ ?_
    rw [← mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hrow y hy) (sq_nonneg _)
  · rw [← sum_mul]
    exact (mul_le_mul_of_nonneg_right hf (by positivity)).trans_eq (by ring)

theorem Scale.count_heavy (h : Scale R u k) (hD : 0 < D) (hD' : D ≤ R^10)
    (hP : ∀ y ∈ Y, ∀ z ∈ Y, (P y - P z).natAbs ≤ R^10)
    (hM : 0 < M) (hf : (∑ y ∈ Y, ‖f y‖ ^ 2) ≤ M ^ 2)
    (hl : ∀ s : ℤ, (∑ y ∈ Y with P y = s, ‖f y‖ ^ 2) ≤
      M ^ 2 / (R : ℝ) ^ (1/8 : ℝ)) :
    ((denominators R).filter fun q ↦
      M ^ 4 < pairMass Y P f (factors D q).modulus * (u : ℝ)^980).card * u ^ 4 ≤ R := by
  let w (q : ℕ) := pairMass Y P f (factors D q).modulus
  let T := (denominators R).filter fun q ↦ M ^ 4 < w q * (u : ℝ)^980
  have hb : (T.card : ℝ) * M ^ 4 ≤ (∑ q ∈ denominators R, w q) * (u : ℝ)^980 := by
    have hs : (∑ _ ∈ T, M ^ 4) ≤ ∑ q ∈ T, w q * (u : ℝ)^980 :=
      sum_le_sum fun _ hq ↦ (mem_filter.mp hq).2.le
    rw [sum_const, nsmul_eq_mul, ← sum_mul] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun _ _ _ ↦ pairMass_nonneg _ _ _ _)) (by positivity))
  have hcard : T.card * u ^ 20 ≤ 3 * R := by
    have he := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (u : ℝ)^20)
    rw [mul_assoc (∑ q ∈ denominators R, w q), ← pow_add, mul_right_comm] at he
    have hs := he.trans (h.pair_sum hD hD' hP hf hl)
    exact_mod_cast le_of_mul_le_mul_right hs (pow_pos hM 4)
  have hu : u ^ 4 * 3 ≤ u ^ 20 :=
    (Nat.mul_le_mul_left _ ((show 3 ≤ 16 by decide).trans h.big)).trans
      ((pow_succ _ _).symm.le.trans (Nat.pow_le_pow_right h.positive (by decide)))
  apply le_of_mul_le_mul_right _ (by decide : 0 < (3 : ℕ))
  rw [mul_assoc, mul_comm R]
  exact (Nat.mul_le_mul_left _ hu).trans hcard

end Odd4.Levels
