module

public import Odd4.Assembly.Tiling
public import Mathlib.Analysis.PSeries

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Assembly

/-!
# Dyadic scales and the bounded range of squared radii
-/

open Filter Odd4.Low Odd4.Sieve

theorem rate_summable : Summable (fun k : ℕ => rate (2 ^ k) ^ 2) := by
  have hs : Summable fun k : ℕ => 1 / (↑(k+1 : ℕ) : ℝ) ^ (3/2 : ℝ) :=
    (summable_nat_add_iff (f := fun m : ℕ => 1 / (m : ℝ) ^ (3/2 : ℝ)) 1).mpr
      (Real.summable_one_div_nat_rpow.mpr (by norm_num))
  apply Summable.of_norm_bounded_eventually hs
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (log_power_le 1 40)] with k hk
  rw [one_mul] at hk
  have hi : (J (k+1) : ℝ) ^ 40 ≤ ↑(k+1 : ℕ) := by exact_mod_cast hk
  have hj : (0 : ℝ) < ↑(k+1 : ℕ) := by positivity
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),rate,J_dyadic]
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [div_pow,div_pow,← pow_mul,← pow_mul,← pow_mul,div_pow,one_pow,
    ← Real.rpow_mul_natCast hj.le,show (3/2 : ℝ) * (↑(2 : ℕ) : ℝ) = ↑(3 : ℕ) by norm_num,
    Real.rpow_natCast]
  calc
    _ ≤ (↑(k+1 : ℕ) : ℝ) / (↑(k+1 : ℕ) : ℝ) ^ 4 := div_le_div_of_nonneg_right hi (by positivity)
    _ = _ := by field_simp

def totalRate : ℝ := ∑' k : ℕ, rate (2 ^ k) ^ 2

theorem totalRate_nonneg : 0 ≤ totalRate := tsum_nonneg fun _ => sq_nonneg _

def index (n : ℕ) := n.sqrt.log2

theorem dyadic {m : ℕ} (hm : Admissible m) :
    (2 ^ index m) ^ 2 ≤ m ∧ m < 4 * (2 ^ index m) ^ 2 := by
  have hp : 0 < m.sqrt := Nat.sqrt_pos.mpr hm.pos
  have hl := Nat.log2_self_le hp.ne'
  have hu := lt_pow_J m.sqrt
  rw [J,pow_succ'] at hu
  change m.sqrt < 2 * 2 ^ index m at hu
  exact ⟨by rw [sq]; exact Nat.le_sqrt.mp hl, (Nat.sqrt_lt.mp hu).trans_eq (by ring)⟩

variable {E : Finset Point} {n : Point → ℕ} {F : Point → ℝ}

theorem translated_energy (E : Finset Point) (v : Point)
    (hf : Summable fun y => F y ^ 2) :
    ∑ x ∈ E, F (x-v) ^ 2 ≤ energy F := by
  have hi : Set.InjOn (fun x => x - v) ↑E := fun _ _ _ _ h => sub_left_inj.mp h
  simpa only [sum_image hi,energy] using
    hf.sum_le_tsum (E.image (fun x => x - v)) (fun _ _ => sq_nonneg _)

theorem average_contracts (E : Finset Point) (m : ℕ)
    (hF : ∀ y, 0 ≤ F y) (hf : Summable fun y => F y ^ 2) :
    ∑ x ∈ E, trim m F x ^ 2 ≤ energy F := by
  have hm := card_sphere_pos m
  have hs : ∑ x ∈ E, ‖∑ v ∈ sphere m, toC F (x - v)‖ ^ 2 ≤
      ((sphere m).card : ℝ) ^ 2 * energy F := by
    refine Large.sum_constant E (sphere m) (fun v x => toC F (x-v)) _ ?_
    intro v _
    simpa only [norm_toC,sq_abs] using translated_energy E v hf
  have hp (x : Point) (_hx : x ∈ E) :
      trim m F x ^ 2 ≤ ‖∑ v ∈ sphere m, toC F (x-v)‖ ^ 2 / ((sphere m).card : ℝ) ^ 2 := by
    refine (pow_le_pow_left₀ (trim_nonneg _ hF _) (trim_le_avgR _ hF _) 2).trans_eq ?_
    rw [← norm_avg_real hF,avg,norm_div,Complex.norm_natCast,div_pow]
  refine (sum_le_sum hp).trans ?_
  rw [← sum_div,div_le_iff₀ (by positivity),mul_comm]
  exact hs

theorem bounded_radii {N : ℕ} (hE : ∀ x ∈ E, n x < N)
    (hF : ∀ y, 0 ≤ F y) (hf : Summable fun y => F y ^ 2) :
    ∑ x ∈ E, trim (n x) F x ^ 2 ≤ (N : ℝ) * energy F := by
  have hm : ∀ x ∈ E, n x ∈ range N := fun x hx => mem_range.mpr (hE x hx)
  calc
    _ = ∑ m ∈ range N, ∑ x ∈ E with n x = m, trim m F x ^ 2 := by
      rw [← sum_fiberwise_of_maps_to hm]
      refine sum_congr rfl fun m _ => sum_congr rfl fun x hx => ?_
      rw [(mem_filter.mp hx).2]
    _ ≤ ∑ _m ∈ range N, energy F :=
      sum_le_sum fun m _ => average_contracts _ m hF hf
    _ = _ := by simp


end Odd4.Assembly
