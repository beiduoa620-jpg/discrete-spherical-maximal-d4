module

public import Odd4.Low.DivisorSums
public import Odd4.Low.CRT
public import Odd4.Low.Weights

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Delta

/-!
# The elementary arithmetic in the delta identity

Grouping the complete character sum by gcd gives a sum over reduced
denominators. A second reindexing turns divisibility into a product `d = q*l`.
-/

open ZMod Odd4.Low

private theorem ram_gcd_fiber {d k : ℕ} (hd : 0 < d) (hk : k ∈ d.divisors) (m : ℤ)
    [NeZero d] :
    ram (d / k) m =
      ∑ a ∈ range d with d.gcd a = k, stdAddChar ((a : ZMod d) * (m : ZMod d)) := by
  have hk0 := Nat.pos_of_mem_divisors hk
  have hkd := Nat.dvd_of_mem_divisors hk
  have hq := Nat.div_pos (Nat.le_of_dvd hd hkd) hk0
  have : NeZero (d / k) := ⟨hq.ne'⟩
  have : NeZero k := ⟨hk0.ne'⟩
  rw [ram_eq, Odd4.Finite.ram,
    sum_units_range (fun a : ZMod (d / k) => stdAddChar (a * (m : ZMod (d / k))))]
  refine sum_bij (fun a _ => k * a) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨hal, hac⟩ := mem_filter.mp ha
    have hal' := Nat.mul_lt_mul_of_pos_left (mem_range.mp hal) hk0
    rw [Nat.mul_div_cancel' hkd] at hal'
    refine mem_filter.mpr ⟨mem_range.mpr hal', ?_⟩
    calc
      _ = (k * (d / k)).gcd (k * a) := by rw [Nat.mul_div_cancel' hkd]
      _ = k := by rw [Nat.gcd_mul_left, hac.symm.gcd_eq_one, mul_one]
  · intro a _ b _ he
    exact Nat.eq_of_mul_eq_mul_left hk0 he
  · intro a ha
    obtain ⟨hal, hag⟩ := mem_filter.mp ha
    have hka : k ∣ a := by rw [← hag]; exact Nat.gcd_dvd_right _ _
    refine ⟨a / k, mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, Nat.mul_div_cancel' hka⟩
    · apply (mul_lt_mul_iff_right₀ hk0).mp
      rw [Nat.mul_div_cancel' hka, Nat.mul_div_cancel' hkd]
      exact mem_range.mp hal
    · rw [Nat.Coprime, Nat.gcd_div hka hkd, Nat.gcd_comm, hag, Nat.div_self hk0]
  · intro a _
    rw [Nat.cast_mul, mul_assoc, Low.std_scale (Nat.div_mul_cancel hkd).symm]
    simp only [map_mul, map_natCast, map_intCast]

theorem sum_ram {d : ℕ} (hd : 0 < d) (m : ℤ) :
    ∑ q ∈ d.divisors, ram q m = if (d : ℤ) ∣ m then (d : ℂ) else 0 := by
  have : NeZero d := ⟨hd.ne'⟩
  rw [← Nat.sum_div_divisors d (fun q => ram q m)]
  calc
    _ = ∑ k ∈ d.divisors, ∑ a ∈ range d with d.gcd a = k,
          stdAddChar ((a : ZMod d) * (m : ZMod d)) :=
        sum_congr rfl (fun _ hk => ram_gcd_fiber hd hk m)
    _ = ∑ a ∈ range d, stdAddChar ((a : ZMod d) * (m : ZMod d)) :=
        sum_fiberwise_of_maps_to (g := Nat.gcd d)
          (fun a _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hd.ne'⟩) _
    _ = ∑ a : ZMod d, stdAddChar (a * (m : ZMod d)) :=
        (sum_zmod_range (fun a : ZMod d => stdAddChar (a * (m : ZMod d)))).symm
    _ = _ := by
      rw [AddChar.sum_mulShift _ (isPrimitive_stdAddChar d), ZMod.card]
      simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
      split <;> simp

theorem sum_denom_products (R : ℕ) (g : ℕ → ℕ → ℂ) :
    ∑ q ∈ Icc 1 (2 * R), ∑ l ∈ Icc 1 (R / q), g q (q * l) =
      ∑ d ∈ Icc 1 R, ∑ q ∈ d.divisors, g q d := by
  calc
    _ = ∑ q ∈ Icc 1 (2 * R), ∑ d ∈ Icc 1 R with q ∣ d, g q d := by
      refine sum_congr rfl ?_
      intro q hq
      have hq0 : 0 < q := (mem_Icc.mp hq).1
      refine sum_bij (fun l _ => q * l) ?_
        (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hq0 h) ?_ (fun _ _ => rfl)
      · intro l hl
        obtain ⟨hl0, hlR⟩ := mem_Icc.mp hl
        have hmul := Nat.mul_le_mul_left q hlR
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hq0 hl0,
          hmul.trans (Nat.mul_div_le R q)⟩, dvd_mul_right q l⟩
      · intro d hd
        obtain ⟨hdR, hqd⟩ := mem_filter.mp hd
        obtain ⟨hd0, hdR'⟩ := mem_Icc.mp hdR
        refine ⟨d / q, mem_Icc.mpr ⟨?_, Nat.div_le_div_right hdR'⟩,
          Nat.mul_div_cancel' hqd⟩
        exact Nat.div_pos (Nat.le_of_dvd hd0 hqd) hq0
    _ = ∑ d ∈ Icc 1 R, ∑ q ∈ Icc 1 (2 * R) with q ∣ d, g q d := by
      simp only [sum_filter]
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      obtain ⟨hd0, hdR⟩ := mem_Icc.mp hd
      refine sum_congr ?_ (fun _ _ => rfl)
      ext q
      simp only [mem_filter, mem_Icc, Nat.mem_divisors]
      constructor
      · exact fun h => ⟨h.2, by omega⟩
      · rintro ⟨hqd, hne⟩
        have h1 := Nat.le_of_dvd hd0 hqd
        have h2 := Nat.pos_of_dvd_of_pos hqd hd0
        exact ⟨⟨h2, by omega⟩, hqd⟩

end Odd4.Delta
