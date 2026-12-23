module

public import Odd4.Low.Weights

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Delta

/-!
# Fourier inversion on the signed interval

The period is much larger than the support needed in the convolution.
The representative interval is used for both spatial differences and frequencies.
-/

open Odd4.Low ZMod

def period (R : ℕ) : ℕ := 256 * R ^ 2

theorem period_pos {R : ℕ} (hR : 0 < R) : 0 < period R := by
  unfold period
  positivity

theorem freq_mem {R : ℕ} (hR : 0 < R) {m : ℤ} (hm : |m| ≤ 80 * (R : ℤ) ^ 2) :
    m ∈ freq R := by
  have hp : 0 < (R : ℤ) ^ 2 := by positivity
  rw [freq, mem_Icc]
  have := abs_le.mp hm
  omega

theorem freq_size {R : ℕ} {t : ℤ} (ht : t ∈ freq R) :
    |(t : ℝ)| ≤ 128 * (R : ℝ) ^ 2 := by
  rw [freq, mem_Icc] at ht
  have h : |t| ≤ 128 * (R : ℤ) ^ 2 := abs_le.mpr (by omega)
  exact_mod_cast h

theorem freq_card (R : ℕ) : (freq R).card = period R := by
  rw [freq, Int.card_Icc, period]
  rw [show 128 * (R : ℤ) ^ 2 - 1 + 1 - -128 * (R : ℤ) ^ 2 =
      ((256 * R ^ 2 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]

theorem freq_inj (R : ℕ) : Set.InjOn (fun m : ℤ => (m : ZMod (period R))) ↑(freq R) := by
  intro a ha b hb he
  change a ∈ freq R at ha
  change b ∈ freq R at hb
  rw [freq, mem_Icc] at ha hb
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b (period R)).mp he
  have habs : |b - a| < (period R : ℤ) := by
    rw [period, abs_lt]
    push_cast
    omega
  rw [← Int.natCast_natAbs] at habs
  have hh : (b - a).natAbs < ((period R : ℤ)).natAbs := by
    simpa only [Int.natAbs_natCast] using Int.ofNat_lt.mp habs
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hh)).symm

theorem sum_freq {R : ℕ} [NeZero (period R)] (g : ZMod (period R) → ℂ) :
    (∑ t ∈ freq R, g t) = ∑ a, g a := by
  rw [← sum_image (f := g) (freq_inj R)]
  have he : (freq R).image (fun t : ℤ => (t : ZMod (period R))) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_iff.mpr (freq_inj R), freq_card, card_univ, ZMod.card]
  rw [he]

theorem phase_std {R : ℕ} [NeZero (period R)] (t m : ℤ) :
    phase R t m = stdAddChar ((t : ZMod (period R)) * (m : ZMod (period R))) := by
  rw [← Int.cast_mul, stdAddChar_coe]
  unfold phase period
  push_cast
  ring_nf

theorem sum_phase_diff {R : ℕ} (hR : 0 < R) {m v : ℤ} (hm : m ∈ freq R) (hv : v ∈ freq R) :
    ∑ t ∈ freq R, phase R t (-v) * phase R t m =
      if v = m then (period R : ℂ) else 0 := by
  have : NeZero (period R) := ⟨(period_pos hR).ne'⟩
  let P := period R
  calc
    _ = ∑ t ∈ freq R, stdAddChar ((t : ZMod P) * (-(v : ZMod P) + (m : ZMod P))) := by
      refine sum_congr rfl fun t _ => ?_
      rw [phase_std, phase_std, ← AddChar.map_add_eq_mul, Int.cast_neg, ← mul_add]
    _ = ∑ t : ZMod P, stdAddChar (t * (-(v : ZMod P) + (m : ZMod P))) :=
      sum_freq (R := R) (fun t => stdAddChar (t * (-(v : ZMod P) + (m : ZMod P))))
    _ = _ := by
      have he : -(v : ZMod P) + (m : ZMod P) = 0 ↔ v = m := by
        rw [neg_add_eq_zero]
        exact ⟨fun h => freq_inj R hv hm h, fun h => by rw [h]⟩
      rw [AddChar.sum_mulShift _ (isPrimitive_stdAddChar P), ZMod.card]
      simp only [he]
      split <;> simp [P]

def dft (R : ℕ) (f : ℤ → ℂ) (t : ℤ) : ℂ :=
  (∑ v ∈ freq R, f v * phase R t (-v)) / (period R : ℂ)

theorem dft_inversion {R : ℕ} (hR : 0 < R) (f : ℤ → ℂ) {m : ℤ} (hm : m ∈ freq R) :
    ∑ t ∈ freq R, dft R f t * phase R t m = f m := by
  have hp : (period R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (period_pos hR).ne'
  simp only [dft, div_mul_eq_mul_div, sum_mul, ← sum_div]
  rw [sum_comm]
  calc
    _ = (∑ v ∈ freq R, if v = m then f v * (period R : ℂ) else 0) / period R := by
      congr 1
      refine sum_congr rfl fun v hv => ?_
      simp only [mul_assoc, ← mul_sum, sum_phase_diff hR hm hv, mul_ite, mul_zero]
    _ = _ := by rw [sum_ite_eq', ite_eq_left hm, mul_div_cancel_right₀ _ hp]

end Odd4.Delta
