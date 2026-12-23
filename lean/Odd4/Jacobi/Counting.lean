module

public import Odd4.Basic
public import Odd4.Jacobi.Integral
public import Odd4.Jacobi.Split

/-!
# A prime recurrence for the four-square count

Count pairs `(q,l)`, where `q` is an integral quaternion of norm `p*n` and
the columns of its matrix modulo `p` lie on the projective line `l`. For each
`l`, left multiplication by a generator of norm `p` parametrizes the possible
`q` by the integral quaternions of norm `n`. Each `q` contributes once, with
`p` extra contributions exactly when all four coordinates are divisible by `p`.
-/

@[expose] public section

namespace Odd4.Jacobi

open Quaternion Finset

/-- Integral quaternions of a prescribed norm. -/
def reps (n : ℕ) : Finset ℍ[ℤ] :=
  (sphere n).map (Quaternion.equivTuple ℤ).symm.toEmbedding

@[simp] theorem mem_reps {n : ℕ} {q : ℍ[ℤ]} : q ∈ reps n ↔ normSq q = (n : ℤ) := by
  rw [reps, mem_map_equiv, mem_sphere, Q_eq, normSq_def']
  rfl

@[simp] theorem card_reps (n : ℕ) : (reps n).card = (sphere n).card :=
  card_map _

section Prime

open scoped Classical

variable {p : ℕ} [hp : Fact p.Prime]

/-- Norm-`p*n` quaternions on a specified projective line are precisely
the left multiples `a*q` with `N(q) = n`, for any generator `a` of norm `p`
on that line. The inverse is `b ↦ (star a * b)/p`. -/
theorem card_onLine (hodd : ¬ 2 ∣ p) (s : Split (ZMod p)) (l : Option (ZMod p)) (n : ℕ) :
    #{b ∈ reps (p * n) | s.onLine l (reduce p b)} = (sphere n).card := by
  obtain ⟨a, ha, haL⟩ := exists_norm_prime hodd (s.onLine l) (s.onLine_nonzero l)
    (s.onLine_norm l) (s.onLine_mul l)
  have hp₀ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.out.ne_zero
  have ha₀ : a ≠ 0 := normSq_ne_zero.mp (ha ▸ hp₀)
  rw [← card_reps]
  symm
  apply card_bij (fun q _ => a * q)
  · intro q hq
    refine mem_filter.mpr ⟨mem_reps.mpr ?_, ?_⟩
    · rw [map_mul, ha, mem_reps.mp hq, Nat.cast_mul]
    · rw [map_mul]
      exact s.onLine_mul _ _ haL _
  · intro q _ r _ h
    exact mul_left_cancel₀ ha₀ h
  · intro b hb
    obtain ⟨hbN, hbL⟩ := mem_filter.mp hb
    have hb₀ : reduce p (star a * b) = 0 := by
      rw [map_mul, reduce_star]
      exact s.onLine_star_mul l _ _ haL hbL
    obtain ⟨q, hq⟩ := reduce_eq_zero.mp hb₀
    have haq : a * q = b := by
      have h := congrArg (a * ·) hq
      rw [← mul_assoc, self_mul_star, ha, Quaternion.coe_mul_eq_smul, mul_smul_comm] at h
      exact ((smul_right_inj hp₀).mp h).symm
    refine ⟨q, mem_reps.mpr ?_, haq⟩
    have h := mem_reps.mp hbN
    rw [← haq, map_mul, ha, Nat.cast_mul] at h
    exact mul_left_cancel₀ hp₀ h

/-- The zero class is empty unless `p ∣ n`, in which case division by `p`
identifies it with the quaternions of norm `n/p`. -/
theorem card_zero_mod (n : ℕ) :
    #{q ∈ reps (p * n) | reduce p q = 0} =
      if p ∣ n then (sphere (n / p)).card else 0 := by
  have hp₀ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.out.ne_zero
  have hcancel {q : ℍ[ℤ]} (hq : (p : ℤ) • q ∈ reps (p * n)) :
      (p : ℤ) * normSq q = n := by
    have h := mem_reps.mp hq
    rw [normSq_smul, sq, mul_assoc, Nat.cast_mul] at h
    exact mul_left_cancel₀ hp₀ h
  by_cases hpn : p ∣ n
  · rw [ite_eq_left hpn, ← card_reps]
    have hdiv : (p : ℤ) * (↑(n / p) : ℤ) = n := by exact_mod_cast Nat.mul_div_cancel' hpn
    symm
    apply card_bij (fun q _ => (p : ℤ) • q)
    · intro q hq
      refine mem_filter.mpr ⟨mem_reps.mpr ?_, reduce_eq_zero.mpr ⟨q, rfl⟩⟩
      rw [normSq_smul, mem_reps.mp hq, sq, mul_assoc, hdiv, Nat.cast_mul]
    · intro q _ r _ h
      exact (smul_right_inj hp₀).mp h
    · intro b hb
      obtain ⟨hb, hb₀⟩ := mem_filter.mp hb
      obtain ⟨q, rfl⟩ := reduce_eq_zero.mp hb₀
      exact ⟨q, mem_reps.mpr (mul_left_cancel₀ hp₀ ((hcancel hb).trans hdiv.symm)), rfl⟩
  · rw [ite_eq_right hpn, card_eq_zero, filter_eq_empty_iff]
    intro b hb hb₀
    obtain ⟨q, rfl⟩ := reduce_eq_zero.mp hb₀
    exact hpn (Int.natCast_dvd_natCast.mp ⟨normSq q, (hcancel hb).symm⟩)

private theorem line_multiplicity (s : Split (ZMod p)) {n : ℕ} {q : ℍ[ℤ]}
    (hq : q ∈ reps (p * n)) :
    (∑ l : Option (ZMod p), if s.onLine l (reduce p q) then 1 else 0) =
      1 + p * (if reduce p q = 0 then 1 else 0) := by
  by_cases hq₀ : reduce p q = 0
  · simp [hq₀, s.onLine_zero, ZMod.card, add_comm]
  have hn : normSq (reduce p q) = 0 := by
    rw [reduce_normSq, mem_reps.mp hq]
    simp
  obtain ⟨l, hl, hu⟩ := s.onLine_unique hq₀ hn
  rw [sum_eq_single_of_mem l (mem_univ _)]
  · simp [hl, hq₀]
  · intro k _ hk
    exact ite_eq_right (fun he => hk (hu k he))

/-- The prime recurrence, written without natural-number subtraction. -/
theorem sphere_prime_rec (hodd : ¬ 2 ∣ p) (n : ℕ) :
    (sphere (p * n)).card + p * (if p ∣ n then (sphere (n / p)).card else 0) =
      (p + 1) * (sphere n).card := by
  obtain ⟨s⟩ := Split.exists_zmod hodd
  have h :
      (∑ l : Option (ZMod p), #{q ∈ reps (p * n) | s.onLine l (reduce p q)}) =
        (p + 1) * (sphere n).card := by
    simp [card_onLine hodd, ZMod.card]
  simp only [card_filter] at h
  rw [sum_comm] at h
  rw [← h, ← card_zero_mod (p := p) n, card_filter, Finset.mul_sum,
    ← card_reps (p * n), card_eq_sum_ones]
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun q hq => (line_multiplicity s hq).symm)

end Prime
end Odd4.Jacobi
