module

public import Odd4.Low.Weyl
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The four-dimensional multiplier before rational modulation

The product of four quadratic estimates gives two powers of time decay.
On the range `time t ≤ R`, interpolation with the spatial estimate trades
one quarter of a time power for eight powers of spatial decay.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset

abbrev RealVec := Fin 4 → ℝ

def maxDist (η : RealVec) : ℝ :=
  univ.sup' univ_nonempty (fun i => torusDist (η i))

theorem torusDist_le_max (η : RealVec) (i : Fin 4) :
    torusDist (η i) ≤ maxDist η := le_sup' (fun j => torusDist (η j)) (mem_univ i)

theorem maxDist_nonneg (η : RealVec) : 0 ≤ maxDist η :=
  (torusDist_nonneg (η 0)).trans (torusDist_le_max η 0)

theorem maxDist_exists (η : RealVec) : ∃ i, maxDist η = torusDist (η i) := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty (fun j => torusDist (η j))
  exact ⟨i, hi⟩

def gain (t : ℤ) : ℝ := (time t) ^ (-7 / 4 : ℝ)

theorem gain_pos (t : ℤ) : 0 < gain t := Real.rpow_pos_of_pos (time_pos t) _
theorem gain_le_one (t : ℤ) : gain t ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (one_le_time t) (by norm_num)

theorem gain_pow (t : ℤ) : gain t ^ 8 = 1 / time t ^ 14 := by
  rw [gain, ← Real.rpow_mul_natCast (time_pos t).le,
    show (-7 / 4 : ℝ) * ↑(8 : ℕ) = -(↑(14 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (time_pos t).le, Real.rpow_natCast, one_div]

theorem inv_sq_le_gain (t : ℤ) : 1 / time t ^ 2 ≤ gain t := by
  rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (time_pos t).le]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_time t) (by norm_num)

def W4 (R : ℕ) (t : ℤ) (η : RealVec) : ℂ := ∏ i, W1 R t (η i)

def pairPhase (η : RealVec) (v : Point) : ℂ := osc (∑ i, η i * v i)

theorem prod_osc {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∏ i ∈ s, osc (f i) = osc (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [prod_insert hi, sum_insert hi, osc_add, ih]

theorem W4_eq (R : ℕ) (t : ℤ) (η : RealVec) :
    W4 R t η =
      (∑ v ∈ cube (4 * R), (window R v : ℂ) * phase R t (Q v) * pairPhase η v) /
        (R : ℂ) ^ 4 := by
  unfold W4 W1
  simp only [avgOsc_eq (fun _ => spatial1_zero t), prod_div_distrib, prod_const, card_univ,
    Fintype.card_fin]
  rw [prod_univ_sum (fun _ : Fin 4 => intBox (4 * R)) (fun i n =>
    spatial1 R t n * osc (η i * n))]
  refine congrArg (· / (R : ℂ) ^ 4) (sum_congr rfl (fun v _ => ?_))
  simp only [spatial1, quadOsc, prod_mul_distrib, prod_osc, window, Complex.ofReal_prod, pairPhase]
  rw [phase_osc, ← mul_sum, slope, Q, Int.cast_sum]
  simp only [Int.cast_pow, div_mul_eq_mul_div]

theorem W4_weyl {R : ℕ} (hR : 64 ≤ R) (t : ℤ) (η : RealVec) :
    ‖W4 R t η‖ ≤ weylCost ^ 2 * (1 + time t / R) ^ 4 / time t ^ 2 := by
  have hW := weylCost_pos
  have ht := time_pos t
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 2 ≠ 0)).mp
  rw [W4, norm_prod, ← prod_pow]
  calc
    _ ≤ ∏ _i : Fin 4, weylCost * (1 + time t / R) ^ 2 / time t :=
      prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun i _ => W1_weyl hR t (η i))
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]; ring

theorem W4_decay {R : ℕ} (hR : 64 ≤ R) (t : ℤ) (η : RealVec) :
    ‖W4 R t η‖ ≤ 9 ^ 3 * decayCost / (1 + R / time t * maxDist η) ^ 64 := by
  obtain ⟨i, hi⟩ := maxDist_exists η
  rw [W4, norm_prod, ← prod_erase_mul _ _ (mem_univ i), hi, mul_div_assoc]
  refine mul_le_mul ?_ (W1_decay hR t (η i)) (norm_nonneg _) (by positivity)
  calc
    _ ≤ ∏ _j ∈ (univ : Finset (Fin 4)).erase i, (9 : ℝ) :=
      prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => W1_le (by omega) t (η j))
    _ = _ := by rw [prod_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]

def multCost : ℝ := 16 * weylCost ^ 2 + 9 ^ 3 * decayCost

theorem multCost_pos : 0 < multCost := by
  have := decayCost_pos
  unfold multCost
  positivity

theorem weylCost_le_multCost : weylCost ^ 2 ≤ multCost := by
  unfold multCost
  nlinarith [sq_nonneg weylCost, decayCost_pos]

private theorem interpolate_decay {w C T X g : ℝ} (hw : 0 ≤ w) (hC : 0 ≤ C)
    (hT : 0 < T) (hX : 0 < X) (hg : 0 ≤ g) (hg' : g ^ 8 = 1 / T ^ 14)
    (hu : w ≤ C / T ^ 2) (hd : w ≤ C / X ^ 64) :
    w ≤ C * g / X ^ 8 := by
  apply (pow_le_pow_iff_left₀ hw (by positivity) (by decide : 8 ≠ 0)).mp
  rw [div_pow, mul_pow, hg', pow_succ w 7]
  refine (mul_le_mul (pow_le_pow_left₀ hw hu 7) hd hw (by positivity)).trans_eq ?_
  ring

/-- The bound used for one dyadic interval of orders and for the common
weight approximation. -/
theorem W4_short {R : ℕ} (hR : 64 ≤ R) {t : ℤ} (ht : time t ≤ R) (η : RealVec) :
    ‖W4 R t η‖ ≤ multCost * gain t / (1 + R / time t * maxDist η) ^ 8 := by
  have ht' := time_pos t
  have hη := maxDist_nonneg η
  have hr : (0 : ℝ) < R := ht'.trans_le ht
  refine interpolate_decay (norm_nonneg _) multCost_pos.le ht' (by positivity) (gain_pos t).le
    (gain_pow t) ?_ ?_
  · refine (W4_weyl hR t η).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    have h : 1 + time t / R ≤ 2 := by linarith [(div_le_one hr).mpr ht]
    have hpow : (1 + time t / R) ^ 4 ≤ 16 := by
      exact (pow_le_pow_left₀ (by positivity) h 4).trans_eq (by norm_num)
    unfold multCost
    nlinarith [mul_le_mul_of_nonneg_left hpow (sq_nonneg weylCost), decayCost_pos]
  · exact (W4_decay hR t η).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))

theorem W4_short_six {R : ℕ} (hR : 64 ≤ R) {t : ℤ} (ht : time t ≤ R) (η : RealVec) :
    ‖W4 R t η‖ ≤ multCost * gain t / (1 + R / time t * maxDist η) ^ 6 := by
  have ht' := time_pos t
  have hη := maxDist_nonneg η
  refine (W4_short hR ht η).trans (div_le_div_of_nonneg_left
    (mul_nonneg multCost_pos.le (gain_pos _).le) (by positivity) ?_)
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (by decide)

end Odd4.Low
