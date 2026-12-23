module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-!
# The prime recurrence for the sum of divisors

A divisor of `p*n` either divides `n` or is `p` times a divisor of `n`.
The overlap consists of `p` times the divisors of `n/p` when `p ∣ n`.
-/

@[expose] public section

namespace Odd4.Jacobi

open Finset

/-- The sum of all positive divisors of `n`. -/
def divisorSum (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

variable {p : ℕ}

private theorem divisors_mul_eq_union (hp : p.Prime) (n : ℕ) :
    (p * n).divisors = n.divisors ∪ n.divisors.image (p * ·) := by
  ext d
  rw [Nat.mem_divisors, mem_union, Nat.mem_divisors, mem_image]
  constructor
  · rintro ⟨hd, hn⟩
    have hn₀ : n ≠ 0 := right_ne_zero_of_mul hn
    by_cases hpd : p ∣ d
    · obtain ⟨e, rfl⟩ := hpd
      exact Or.inr ⟨e, Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_iff_left hp.pos).mp hd, hn₀⟩,
        rfl⟩
    · exact Or.inl ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd, hn₀⟩
  · rintro (⟨hd, hn⟩ | ⟨e, he, rfl⟩)
    · exact ⟨hd.trans (Nat.dvd_mul_left _ _), mul_ne_zero hp.ne_zero hn⟩
    · obtain ⟨he, hn⟩ := Nat.mem_divisors.mp he
      exact ⟨(Nat.mul_dvd_mul_iff_left hp.pos).mpr he, mul_ne_zero hp.ne_zero hn⟩

private theorem divisors_mul_inter (hp : p.Prime) (n : ℕ) :
    n.divisors ∩ n.divisors.image (p * ·) =
      if p ∣ n then (n / p).divisors.image (p * ·) else ∅ := by
  by_cases hpn : p ∣ n
  · rw [ite_eq_left hpn]
    ext d
    rw [mem_inter, mem_image, mem_image]
    constructor
    · rintro ⟨hd, e, _, rfl⟩
      obtain ⟨hd, hn⟩ := Nat.mem_divisors.mp hd
      have hn₀ := Nat.div_ne_zero_iff.mpr
        ⟨hp.ne_zero, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hpn⟩
      exact ⟨e, Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hpn).mpr hd, hn₀⟩, rfl⟩
    · rintro ⟨e, he, rfl⟩
      obtain ⟨he, hn⟩ := Nat.mem_divisors.mp he
      have hn₀ : n ≠ 0 := by rintro rfl; simp at hn
      exact ⟨Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hpn).mp he, hn₀⟩,
        e, Nat.mem_divisors.mpr ⟨he.trans (Nat.div_dvd_of_dvd hpn), hn₀⟩, rfl⟩
  · rw [ite_eq_right hpn, eq_empty_iff_forall_notMem]
    intro d hd
    obtain ⟨hd, hd'⟩ := mem_inter.mp hd
    obtain ⟨e, _, rfl⟩ := mem_image.mp hd'
    exact hpn ((Nat.dvd_mul_right _ _).trans (Nat.mem_divisors.mp hd).1)

private theorem sum_mul_image (hp : p.Prime) (n : ℕ) :
    ∑ d ∈ n.divisors.image (p * ·), d = p * divisorSum n := by
  rw [sum_image, divisorSum, Finset.mul_sum]
  exact fun _ _ _ _ h => mul_left_cancel₀ hp.ne_zero h

theorem divisorSum_prime_rec (hp : p.Prime) (n : ℕ) :
    divisorSum (p * n) + p * (if p ∣ n then divisorSum (n / p) else 0) =
      (p + 1) * divisorSum n := by
  have h := sum_union_inter (f := fun d : ℕ => d) (s₁ := n.divisors)
    (s₂ := n.divisors.image (p * ·))
  rw [← divisors_mul_eq_union hp n, divisors_mul_inter hp n, sum_mul_image hp n] at h
  have hi : (∑ d ∈ (if p ∣ n then (n / p).divisors.image (p * ·) else ∅), d) =
      p * (if p ∣ n then divisorSum (n / p) else 0) := by
    split
    · exact sum_mul_image hp _
    · simp
  rw [hi] at h
  change divisorSum (p * n) + _ = divisorSum n + _ at h
  rw [h]
  ring

theorem odd_prime_factor {n : ℕ} (hn : ¬ 4 ∣ n) (h₁ : n ≠ 1) (h₂ : n ≠ 2) :
    ∃ p : ℕ, p.Prime ∧ ¬ 2 ∣ p ∧ p ∣ n := by
  by_cases he : 2 ∣ n
  · obtain ⟨m, rfl⟩ := he
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    refine ⟨p, hp, ?_, hpm.trans (Nat.dvd_mul_left _ _)⟩
    intro h
    exact hn (Nat.mul_dvd_mul (dvd_refl 2) (h.trans hpm))
  · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h₁
    exact ⟨p, hp, fun h => he (h.trans hpn), hpn⟩

end Odd4.Jacobi
