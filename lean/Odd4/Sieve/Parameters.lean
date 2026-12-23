module

public import Odd4.Sieve.Product
public import Odd4.Low.CommonWeight
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Sieve

/-!
# Scales for selecting one prime divisor of the denominator

At scale R we write j = J R and l = J j. We sieve by the primes
j^128 < p ≤ 2^z where z = floor(log₂ R / (128 l)). The loss of 32 l
factors at the even truncation leaves a fourth power of room in R.
The length bound H is eventually smaller than every fixed power of R.
-/

open Filter Odd4.Low

theorem lt_pow_J (R : ℕ) : R < 2 ^ J R := by
  rw [J, Nat.log2_eq_log_two]
  exact Nat.lt_pow_succ_log_self (by decide) R

theorem pow_J_le {R : ℕ} (hr : 0 < R) : 2 ^ J R ≤ 2 * R := by
  rw [J, pow_succ', Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
  exact Nat.log2_self_le hr.ne'

theorem tendsto_J : Tendsto J atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (2 ^ b : ℕ)] with R hR
  exact (Nat.lt_of_not_ge (fun h : J R ≤ b =>
    (lt_pow_J R).not_ge ((Nat.pow_le_pow_right (by decide) h).trans hR))).le

theorem poly_le_pow (c m : ℕ) :
    ∀ᶠ k : ℕ in atTop, c * k ^ m ≤ 2 ^ k := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt m
    (by norm_num : (1 : ℝ) < 2)).const_mul (c : ℝ)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with k hk
  rw [← mul_div_assoc, div_lt_one (by positivity)] at hk
  exact_mod_cast hk.le

theorem log_power_le (c m : ℕ) :
    ∀ᶠ R : ℕ in atTop, c * J R ^ m ≤ R := by
  filter_upwards [tendsto_J.eventually (poly_le_pow (2*c) m),
    eventually_gt_atTop 0] with R h hr
  rw [mul_assoc] at h
  exact (Nat.mul_le_mul_left_iff (by decide : 0 < 2)).mp (h.trans (pow_J_le hr))

def z (R : ℕ) : ℕ := R.log2 / (128 * J (J R))

def upper (R : ℕ) : ℕ := 2 ^ z R

def H (R : ℕ) : ℕ := (J R) ^ 2 * upper R

def degree (R : ℕ) : ℕ := 32 * J (J R)

def pool (R : ℕ) := medium (J R ^ 128) (upper R)

def band (R : ℕ) := Ioc (smallCut R) (2 * R)

theorem upper_pos (R : ℕ) : 0 < upper R := pow_pos (by decide) _

theorem z_mul_le (R : ℕ) : z R * (128 * J (J R)) ≤ R.log2 := Nat.div_mul_le_self _ _

theorem upper_le {R : ℕ} (hr : 0 < R) : upper R ≤ R :=
  (Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) (Nat.div_le_self _ _)).trans
    (Nat.log2_self_le hr.ne')

theorem upper_degree {R : ℕ} (hr : 0 < R) : (upper R ^ degree R) ^ 4 ≤ R := by
  rw [upper, ← pow_mul, ← pow_mul, degree]
  apply le_trans _ (Nat.log2_self_le hr.ne')
  apply Nat.pow_le_pow_right (by decide)
  convert z_mul_le R using 1
  ring

theorem upper_power_le (c : ℕ) :
    ∀ᶠ R : ℕ in atTop, upper R ^ c ≤ R := by
  filter_upwards [(tendsto_J.comp tendsto_J).eventually (eventually_ge_atTop c),
    eventually_gt_atTop 0] with R hc hr
  change c ≤ J (J R) at hc
  rw [upper, ← pow_mul]
  exact (Nat.pow_le_pow_right (by decide)
    ((Nat.mul_le_mul_left _ (show c ≤ 128 * J (J R) by omega)).trans (z_mul_le R))).trans
      (Nat.log2_self_le hr.ne')

theorem H_power_le (c : ℕ) : ∀ᶠ R : ℕ in atTop, H R ^ c ≤ R := by
  filter_upwards [upper_power_le (c*2), log_power_le 1 (2*(c*2))] with R hz hj
  rw [one_mul] at hj
  apply le_of_pow_le_pow_left₀ (n := 2) (by omega) (by positivity)
  rw [H, ← pow_mul, mul_pow, ← pow_mul, sq R]
  exact Nat.mul_le_mul hj hz


structure Regular (R : ℕ) : Prop where
  big : 64 ≤ R
  power : J R ^ 8 ≤ R
  logs : 256 * J (J R) ≤ J R
  height : H R ^ 20 ≤ R

theorem eventually_regular : ∀ᶠ R : ℕ in atTop, Regular R := by
  filter_upwards [eventually_ge_atTop 64, log_power_le 1 8,
    tendsto_J.eventually (log_power_le 256 1), H_power_le 20] with R h hp hl hz
  exact ⟨h,by simpa using hp,by simpa using hl,hz⟩

variable {R : ℕ}

theorem Regular.pos (h : Regular R) : 0 < R := lt_of_lt_of_le (by decide) h.big

theorem Regular.z_lower (h : Regular R) : J R ≤ 256 * J (J R) * z R := by
  have hl := h.logs
  have hj := J_pos (J R)
  have hz : 1 ≤ z R := by
    rw [z, Nat.le_div_iff_mul_le (by positivity), one_mul]
    change 256 * J (J R) ≤ R.log2 + 1 at hl
    omega
  have he := Nat.div_add_mod R.log2 (128 * J (J R))
  have hu := Nat.mod_lt R.log2 (by positivity : 0 < 128 * J (J R))
  change 128 * J (J R) * z R + _ = R.log2 at he
  have hm := Nat.mul_le_mul_left (128 * J (J R)) hz
  conv_rhs => rw [show 256 * J (J R) * z R = 2 * (128 * J (J R) * z R) by ring]
  change R.log2 + 1 ≤ _
  omega

theorem Regular.cut_pos (h : Regular R) : 0 < smallCut R := by
  have hj := J_pos R
  exact Nat.div_pos ((Nat.pow_le_pow_right hj (by decide : 2 ≤ 8)).trans h.power)
    (by positivity)

theorem Regular.cut_lower (h : Regular R) :
    R ≤ smallCut R * (2 * J R ^ 2) := by
  have hm := Nat.div_add_mod R (J R ^ 2)
  have hj := J_pos R
  have hr := Nat.mod_lt R (by positivity : 0 < J R ^ 2)
  have hp := Nat.mul_le_mul_left (J R ^ 2) h.cut_pos
  change J R ^ 2 * 1 ≤ J R ^ 2 * (R / J R ^ 2) at hp
  rw [smallCut, show R / J R ^ 2 * (2 * J R ^ 2) = 2 * (J R ^ 2 * (R / J R ^ 2)) by ring]
  omega

theorem Regular.error (h : Regular R) :
    (upper R : ℝ) ^ degree R / smallCut R ≤ 2 / (J R : ℝ) := by
  have hu := upper_degree h.pos
  have hj := J_pos R
  have hp : upper R ^ degree R * J R ^ 3 ≤ R := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by omega) (by positivity)
    rw [mul_pow, ← pow_mul (J R), sq R]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_right (pow_pos (upper_pos R) _)
      (by decide : 2 ≤ 4)).trans hu) ((Nat.pow_le_pow_right hj (by decide : 3 * 2 ≤ 8)).trans h.power)
  have hn : upper R ^ degree R * J R ≤ 2 * smallCut R := by
    apply (Nat.mul_le_mul_right_iff (by positivity : 0 < J R ^ 2)).mp
    convert hp.trans h.cut_lower using 1 <;> ring
  have hc := h.cut_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hn

theorem H_lower (R : ℕ) : (J R) ^ 2 ≤ H R :=
  Nat.le_mul_of_pos_right _ (upper_pos R)

theorem Regular.H_ge (h : Regular R) : 2 ≤ H R := by
  have hl := h.logs
  have hj := J_pos (J R)
  exact (show 2 ≤ J R by omega).trans
    ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (H_lower R))

theorem mem_band {q : ℕ} : q ∈ band R ↔ smallCut R < q ∧ q ≤ 2 * R :=
  mem_Ioc

theorem band_subset (R : ℕ) : band R ⊆ Icc 1 (2 * R) := by
  intro q hq
  obtain ⟨h1,h2⟩ := mem_band.mp hq
  exact mem_Icc.mpr ⟨by omega,h2⟩

theorem mul_gt_of_mem_band {q : ℕ} (hq : q ∈ band R) :
    R < q * J R ^ 2 := by
  have hj := J_pos R
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (mem_band.mp hq).1


end Odd4.Sieve
