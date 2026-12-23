module

public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A change of variables for odd moduli

For odd `q`, the equation `u² + v² = -1` over `ZMod q` gives a permutation
of pairs which sends `x² + y²` to its negative. This will determine the
fourth power of a quadratic Gauss sum without specifying a square root.
-/

@[expose] public section

namespace Odd4.Low

theorem two_unit {q : ℕ} (hq : Odd q) : IsUnit (2 : ZMod q) := by
  simpa using (ZMod.isUnit_iff_coprime 2 q).mpr (Nat.coprime_two_left.mpr hq)

private theorem square_zero_lift {p m : ℕ} [NeZero (p * m)] (hpm : p ∣ m)
    (x : ZMod (p * m)) (hx : ZMod.castHom (dvd_mul_left m p) (ZMod m) x = 0) :
    x ^ 2 = 0 := by
  have hmx : m ∣ x.val := by
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (ZMod.castHom (dvd_mul_left m p) (ZMod m)),
      ZMod.natCast_zmod_val, hx]
  have h : p * m ∣ x.val * x.val := Nat.mul_dvd_mul (hpm.trans hmx) hmx
  rw [sq, ← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  exact h

private theorem rescale {R : Type*} [CommRing R] (x y t : R)
    (ht : 2 * t = 1) (hxy : (x ^ 2 + y ^ 2 + 1) ^ 2 = 0) :
    ∃ u v : R, u ^ 2 + v ^ 2 = -1 := by
  let e := x ^ 2 + y ^ 2 + 1
  refine ⟨x * (1 + t * e), y * (1 + t * e), ?_⟩
  change e ^ 2 = 0 at hxy
  calc
    _ = (x ^ 2 + y ^ 2) * (1 + 2 * t * e + t ^ 2 * e ^ 2) := by ring
    _ = (e - 1) * (1 + e) := by rw [ht, hxy]; dsimp [e]; ring
    _ = -1 := by linear_combination hxy

/-- A solution modulo every odd natural number, including `1`. -/
theorem neg_one_two_squares {q : ℕ} (hq : Odd q) :
    ∃ u v : ZMod q, u ^ 2 + v ^ 2 = -1 := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases hq1 : q = 1
    · subst q
      exact ⟨0, 0, Subsingleton.elim _ _⟩
    obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd hq1
    have hm : Odd m := hq.of_dvd_nat (dvd_mul_left m p)
    have hmp : 0 < m := by obtain ⟨k, hk⟩ := hm; omega
    have hlt : m < p * m := by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hmp
    obtain ⟨a, b, hab⟩ := ih m hlt hm
    by_cases hpm : p ∣ m
    · have : NeZero (p * m) := ⟨Nat.mul_ne_zero hp.ne_zero hmp.ne'⟩
      obtain ⟨x, hx⟩ := ZMod.castHom_surjective (dvd_mul_left m p) a
      obtain ⟨y, hy⟩ := ZMod.castHom_surjective (dvd_mul_left m p) b
      refine rescale x y 2⁻¹ (ZMod.mul_inv_of_unit _ (two_unit hq)) ?_
      apply square_zero_lift hpm
      simp only [map_add, map_pow, map_one, hx, hy, hab, neg_add_cancel]
    · have : Fact p.Prime := ⟨hp⟩
      obtain ⟨u, v, huv⟩ := ZMod.sq_add_sq p (-1)
      let e := ZMod.chineseRemainder (hp.coprime_iff_not_dvd.mpr hpm)
      refine ⟨e.symm (u, a), e.symm (v, b), e.injective ?_⟩
      rw [map_add, map_pow, map_pow, e.apply_symm_apply, e.apply_symm_apply, map_neg, map_one]
      exact Prod.ext huv hab

/-- Multiplication by `u + iv` in the quadratic algebra with `i² = -1`. -/
def negateSquaresEquiv {R : Type*} [CommRing R] (u v : R) (h : u ^ 2 + v ^ 2 = -1) :
    Equiv.Perm (R × R) where
  toFun z := (u * z.1 - v * z.2, v * z.1 + u * z.2)
  invFun z := (-u * z.1 - v * z.2, v * z.1 - u * z.2)
  left_inv := by
    rintro ⟨x, y⟩
    apply Prod.ext
    · dsimp; linear_combination -x * h
    · dsimp; linear_combination -y * h
  right_inv := by
    rintro ⟨x, y⟩
    apply Prod.ext
    · dsimp; linear_combination -x * h
    · dsimp; linear_combination -y * h

theorem negateSquaresEquiv_sq {R : Type*} [CommRing R] (u v : R)
    (h : u ^ 2 + v ^ 2 = -1) (z : R × R) :
    (negateSquaresEquiv u v h z).1 ^ 2 + (negateSquaresEquiv u v h z).2 ^ 2 =
      -(z.1 ^ 2 + z.2 ^ 2) := by
  change (u * z.1 - v * z.2) ^ 2 + (v * z.1 + u * z.2) ^ 2 = _
  linear_combination (z.1 ^ 2 + z.2 ^ 2) * h

end Odd4.Low
