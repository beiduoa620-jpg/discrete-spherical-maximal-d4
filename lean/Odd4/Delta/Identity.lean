module

public import Odd4.Delta.Bumps
public import Odd4.Delta.Ramanujan

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Delta

/-!
# A smooth finite delta expansion

For each nonzero integer `m`, the positive divisors occur in pairs `d, |m|/d`.
Alternation cancels every such pair. At zero the unpaired contribution is
exactly the mass used in the normalisation.
-/

open Odd4.Low

def factor (R d : ℕ) (m : ℤ) : ℂ :=
  alt (d / (R : ℝ)) ((m : ℝ) / (d * (R : ℝ)))

def raw (R q : ℕ) (m : ℤ) : ℂ :=
  ∑ l ∈ Icc 1 (R / q),
    (((κ R : ℂ) * R) / ↑(q * l) : ℂ) * factor R (q * l) m

theorem factor_nonzero_arg {R d : ℕ} (hR : 0 < R) {m : ℤ} (hd : d ∈ m.natAbs.divisors) :
    factor R d m = alt (d / (R : ℝ)) ((m.natAbs / d : ℕ) / (R : ℝ)) := by
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have hm : (↑(m.natAbs / d) : ℝ) * (d : ℝ) = |(m : ℝ)| := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  unfold factor
  rw [← alt_abs _ ((m : ℝ) / _), abs_div, abs_of_pos (by positivity : 0 < (d : ℝ) * R), ← hm]
  congr 1
  field_simp

theorem factor_swap {R d : ℕ} (hR : 0 < R) {m : ℤ} (hd : d ∈ m.natAbs.divisors) :
    factor R (m.natAbs / d) m = -factor R d m := by
  obtain ⟨hdv, hne⟩ := Nat.mem_divisors.mp hd
  have hd' : m.natAbs / d ∈ m.natAbs.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdv, hne⟩
  rw [factor_nonzero_arg hR hd', factor_nonzero_arg hR hd, Nat.div_div_self hdv hne, alt_swap]

theorem factor_large {R d : ℕ} (hR : 0 < R) (hd : R ≤ d) (m : ℤ) :
    factor R d m = 0 := by
  apply alt_left
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ d / (R : ℝ)),
      one_le_div (by positivity : 0 < (R : ℝ))]
  exact_mod_cast hd

theorem factor_support {R d : ℕ} (hR : 0 < R) (hd : 0 < d) (m : ℤ)
    (hm : (R : ℤ) ^ 2 ≤ |m|) : factor R d m = 0 := by
  rcases le_total R d with h | h
  · exact factor_large hR h m
  apply alt_right
  rw [abs_div, abs_of_pos (by positivity : 0 < (d : ℝ) * R),
      one_le_div (by positivity : 0 < (d : ℝ) * R)]
  have h' : (R : ℝ) ^ 2 ≤ |(m : ℝ)| := by exact_mod_cast hm
  exact (mul_le_mul_of_nonneg_right (show (d : ℝ) ≤ R by exact_mod_cast h)
    (by positivity : 0 ≤ (R : ℝ))).trans (by simpa only [sq] using h')

theorem raw_support {R q : ℕ} (hR : 0 < R) (hq : 0 < q) (m : ℤ)
    (hm : (R : ℤ) ^ 2 ≤ |m|) : raw R q m = 0 := by
  apply sum_eq_zero
  intro l hl
  rw [factor_support hR (Nat.mul_pos hq (mem_Icc.mp hl).1) m hm, mul_zero]

theorem divisor_cancellation {R : ℕ} (hR : 0 < R) (m : ℤ) :
    (∑ d ∈ Icc 1 R, if (d : ℤ) ∣ m then factor R d m else 0) =
      if m = 0 then (mass R : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst m
    simp only [dvd_zero, ite_true, factor, Int.cast_zero, zero_div, alt_zero,
      w, mass, Complex.ofReal_sum]
  rw [ite_eq_right hm, ← sum_filter]
  have hs : (Icc 1 R).filter (fun d : ℕ => (d : ℤ) ∣ m) ⊆ m.natAbs.divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp (mem_filter.mp hd).2,
      Int.natAbs_ne_zero.mpr hm⟩
  have hvan : ∀ d ∈ m.natAbs.divisors, d ∉ (Icc 1 R).filter (fun d : ℕ => (d : ℤ) ∣ m) →
      factor R d m = 0 := by
    intro d hd hnot
    refine factor_large hR (le_of_not_ge ?_) m
    intro hle
    exact hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, hle⟩,
      Int.natCast_dvd.mpr (Nat.dvd_of_mem_divisors hd)⟩)
  rw [sum_subset hs hvan]
  have hneg : (∑ d ∈ m.natAbs.divisors, factor R d m) =
      -(∑ d ∈ m.natAbs.divisors, factor R d m) := by
    rw [← sum_neg_distrib]
    calc
      _ = ∑ d ∈ m.natAbs.divisors, factor R (m.natAbs / d) m :=
        (Nat.sum_div_divisors _ (fun d => factor R d m)).symm
      _ = _ := sum_congr rfl fun _ hd => factor_swap hR hd
  have hit := eq_neg_iff_add_eq_zero.mp hneg
  rw [← two_mul] at hit
  exact (mul_eq_zero.mp hit).resolve_left two_ne_zero

/-- Exact replacement for (2.3), valid before periodisation on the whole line. -/
theorem delta_raw {R : ℕ} (hR : 64 ≤ R) (m : ℤ) :
    (∑ q ∈ Icc 1 (2 * R), raw R q m * ram q m) =
      if m = 0 then (R : ℂ) ^ 2 else 0 := by
  let g : ℕ → ℕ → ℂ := fun q d => (κ R * (R : ℂ) / d) * factor R d m * ram q m
  have hr : 0 < R := by omega
  calc
    _ = ∑ q ∈ Icc 1 (2 * R), ∑ l ∈ Icc 1 (R / q), g q (q * l) := by
      simp only [raw, sum_mul, g]
    _ = ∑ d ∈ Icc 1 R, ∑ q ∈ d.divisors, g q d := sum_denom_products R g
    _ = (κ R * (R : ℂ)) * ∑ d ∈ Icc 1 R,
        if (d : ℤ) ∣ m then factor R d m else 0 := by
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro d hd
      have hd0 : 0 < d := (mem_Icc.mp hd).1
      simp only [g, ← mul_sum, sum_ram hd0]
      split
      · have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
        field_simp
      · simp
    _ = _ := by
      rw [divisor_cancellation hr]
      split
      · have h : (κ R : ℂ) * mass R = R := by exact_mod_cast κ_mass hR
        rw [mul_right_comm, h, sq]
      · exact mul_zero _

end Odd4.Delta
