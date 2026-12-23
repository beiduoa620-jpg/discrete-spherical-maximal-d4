module

public import Odd4.Basic
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.NumberTheory.Divisors

/-!
# Doubling an even squared radius

The integral linear map `U` doubles the sum of the four squares. If that
sum is divisible by four, the coordinates in each pair have the same
parity, so the half-sums and half-differences give an integral inverse.
This gives the sphere bijection used in the paper's treatment of weights
depending on the power of two.
-/

@[expose] public section

namespace Odd4

/-- The injection `(a,b,c,d) ↦ (a+b,a-b,c+d,c-d)` from the valuation reduction. -/
def U : Point →ₗ[ℤ] Point where
  toFun v := ![v 0 + v 1, v 0 - v 1, v 2 + v 3, v 2 - v 3]
  map_add' v w := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' c v := by
    funext i
    fin_cases i <;> simp <;> ring

theorem U_apply (v : Point) :
    U v = ![v 0 + v 1, v 0 - v 1, v 2 + v 3, v 2 - v 3] := rfl

theorem U_U (v : Point) : U (U v) = (2 : ℤ) • v := by
  funext i
  fin_cases i <;> simp [U_apply] <;> ring

theorem U_injective : Function.Injective U := by
  intro v w h
  have h' := congrArg U h
  rw [U_U, U_U] at h'
  exact (smul_right_inj (show (2 : ℤ) ≠ 0 by decide)).mp h'

theorem Q_U (v : Point) : Q (U v) = 2 * Q v := by
  simp [Q_eq, U_apply]
  ring

theorem exists_U_of_four_dvd {v : Point} (hv : 4 ∣ Q v) : ∃ y : Point, U y = v := by
  rw [Q_eq] at hv
  have h₀ := Int.sq_emod_four (v 0)
  have h₁ := Int.sq_emod_four (v 1)
  have h₂ := Int.sq_emod_four (v 2)
  have h₃ := Int.sq_emod_four (v 3)
  have hpairs : v 0 % 2 = v 1 % 2 ∧ v 2 % 2 = v 3 % 2 := by omega
  refine ⟨![(v 0 + v 1) / 2, (v 0 - v 1) / 2, (v 2 + v 3) / 2, (v 2 - v 3) / 2], ?_⟩
  funext i
  clear hv h₀ h₁ h₂ h₃
  fin_cases i <;> simp [U_apply] <;> omega

/-- The embedding induced by `j` iterates of `U`. -/
def UEmbedding (j : ℕ) : Point ↪ Point :=
  ⟨U^[j], U_injective.iterate j⟩

@[simp] theorem UEmbedding_apply (j : ℕ) (v : Point) : UEmbedding j v = U^[j] v := rfl

/-- The exact image statement for doubling an even squared radius. -/
theorem sphere_two_mul {m : ℕ} (hm : 2 ∣ m) :
    sphere (2 * m) = (sphere m).map (UEmbedding 1) := by
  ext v
  rw [mem_sphere, Finset.mem_map]
  constructor
  · intro hv
    have hd : 4 ∣ Q v := by
      rw [hv]
      exact_mod_cast (show 4 ∣ 2 * m from Nat.mul_dvd_mul (dvd_refl 2) hm)
    obtain ⟨y, rfl⟩ := exists_U_of_four_dvd hd
    rw [Q_U, Nat.cast_mul, Nat.cast_ofNat] at hv
    exact ⟨y, mem_sphere.mpr (mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hv), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    change Q (U y) = _
    rw [Q_U, mem_sphere.mp hy, Nat.cast_mul, Nat.cast_ofNat]

theorem sphere_card_two_mul {m : ℕ} (hm : 2 ∣ m) :
    (sphere (2 * m)).card = (sphere m).card := by
  rw [sphere_two_mul hm, Finset.card_map]

/-- Iteration of the sphere bijection from squared radius `2*a`. -/
theorem sphere_two_pow_succ_mul (j a : ℕ) :
    sphere (2 ^ (j + 1) * a) = (sphere (2 * a)).map (UEmbedding j) := by
  induction j with
  | zero =>
    ext v
    simp [UEmbedding]
  | succ j ih =>
    rw [pow_succ' 2 (j + 1), mul_assoc, sphere_two_mul, ih, Finset.map_map]
    · congr 1
      ext v : 1
      exact (Function.iterate_succ_apply' U j v).symm
    · exact (dvd_pow_self 2 (Nat.succ_ne_zero j)).trans (Nat.dvd_mul_right _ _)

theorem sphere_card_two_pow_succ_mul (j a : ℕ) :
    (sphere (2 ^ (j + 1) * a)).card = (sphere (2 * a)).card := by
  rw [sphere_two_pow_succ_mul, Finset.card_map]

namespace Jacobi

/-- Doubling an even integer leaves its divisors not divisible by four unchanged. -/
theorem divisors_filter_two_mul {m : ℕ} (hm : 2 ∣ m) :
    (2 * m).divisors.filter (fun d => ¬ 4 ∣ d) = m.divisors.filter (fun d => ¬ 4 ∣ d) := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, hn⟩, hd₄⟩
    refine ⟨⟨?_, right_ne_zero_of_mul hn⟩, hd₄⟩
    by_cases he : 2 ∣ d
    · obtain ⟨e, rfl⟩ := he
      obtain ⟨k, rfl⟩ := hm
      have hoe : ¬ 2 ∣ e := fun h => hd₄ (Nat.mul_dvd_mul (dvd_refl 2) h)
      have hcop := (Nat.prime_two.coprime_iff_not_dvd.mpr hoe).symm
      rw [Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at hd ⊢
      exact hcop.dvd_of_dvd_mul_left hd
    · exact (Nat.prime_two.coprime_iff_not_dvd.mpr he).symm.dvd_of_dvd_mul_left hd
  · rintro ⟨⟨hd, hm₀⟩, hd₄⟩
    exact ⟨⟨hd.trans (Nat.dvd_mul_left _ _), mul_ne_zero (by decide) hm₀⟩, hd₄⟩

end Jacobi
end Odd4
