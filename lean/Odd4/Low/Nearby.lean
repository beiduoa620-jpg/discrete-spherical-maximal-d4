module

public import Odd4.Low.Translate
public import Odd4.Averages
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Nearby rational vectors with small error

For a fixed primitive vector `a/q` and another point `b/s`, define the
integer errors `s*aᵢ - q*bᵢ`. If all four errors are constant, primitivity
forces all denominators to agree. Otherwise a nonconstant coordinate
supplies disjoint translates in the cyclic group of order `q`.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset

abbrev GridPoint := ℕ × Point

/-- The denominator is the order in the rational torus. -/
def Primitive (p : GridPoint) : Prop :=
  ∀ m : ℤ, (∀ i, (p.1 : ℤ) ∣ m * p.2 i) → (p.1 : ℤ) ∣ m

/-- A closed cube around `ξ`, expressed after multiplication by each denominator. -/
def Near (ξ : Fin 4 → ℝ) (δ : ℝ) (p : GridPoint) : Prop :=
  ∀ i, |(p.2 i : ℝ) - (p.1 : ℝ) * ξ i| ≤ (p.1 : ℝ) * δ

def crossError (z p : GridPoint) (i : Fin 4) : ℤ :=
  (p.1 : ℤ) * z.2 i - (z.1 : ℤ) * p.2 i

theorem crossError_mod (z p : GridPoint) (i : Fin 4) :
    (crossError z p i : ZMod z.1) = (z.2 i : ZMod z.1) * (p.1 : ZMod z.1) := by
  simp only [crossError, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    zero_mul, sub_zero, mul_comm]

theorem crossError_eq_imp_modEq {z p p' : GridPoint} (hz : Primitive z)
    (he : ∀ i, crossError z p i = crossError z p' i) :
    p.1 ≡ p'.1 [MOD z.1] := by
  rw [Nat.modEq_iff_dvd]
  apply hz
  intro i
  refine ⟨p'.2 i - p.2 i, ?_⟩
  have hi := he i
  unfold crossError at hi
  linarith

theorem crossError_bound {ξ : Fin 4 → ℝ} {δ ε : ℝ} {z p : GridPoint}
    (hz : Near ξ ε z) (hp : Near ξ δ p) (i : Fin 4) :
    |(crossError z p i : ℝ)| ≤ (z.1 : ℝ) * p.1 * (δ + ε) := by
  have he : (crossError z p i : ℝ) =
      p.1 * ((z.2 i : ℝ) - z.1 * ξ i) - z.1 * ((p.2 i : ℝ) - p.1 * ξ i) := by
    unfold crossError
    push_cast
    ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hz i) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (hp i) (Nat.cast_nonneg _))).trans_eq ?_
  ring

section Small

variable {S : ℕ} {δ : ℝ} {ξ : Fin 4 → ℝ} {P : Finset GridPoint}

private theorem near_same_denominator {p p' : GridPoint}
    (hSδ : 32 * (S : ℝ) * δ ≤ 1) (hδ : 0 < δ)
    (hp : Near ξ δ p) (hp' : Near ξ δ p') (hs : p.1 < 2 * S) (he : p.1 = p'.1) :
    p = p' := by
  refine Prod.ext he (funext fun i => ?_)
  have hi := hp' i
  rw [← he] at hi
  have hs' : (p.1 : ℝ) < 2 * (S : ℝ) := by exact_mod_cast hs
  have h : |(p.2 i : ℝ) - (p'.2 i : ℝ)| < 1 := by
    rw [← sub_sub_sub_cancel_right (p.2 i : ℝ) (p'.2 i : ℝ) ((p.1 : ℝ) * ξ i)]
    refine (abs_sub _ _).trans_lt ((add_le_add (hp i) hi).trans_lt ?_)
    nlinarith [mul_lt_mul_of_pos_right hs' hδ]
  have h' : |p.2 i - p'.2 i| < (1 : ℤ) := by exact_mod_cast h
  rw [abs_lt] at h'
  omega

theorem denom_injective_small {q : ℕ} (hq : S ≤ q)
    (hSδ : 32 * (S : ℝ) * δ ≤ 1) (hδ : 0 < δ)
    (hP : ∀ p ∈ P, S ≤ p.1 ∧ p.1 < 2 * S ∧ Near ξ δ p) :
    Set.InjOn (fun p : GridPoint => (p.1 : ZMod q)) P := by
  intro p hp p' hp' he
  obtain ⟨hp₁, hp₂, hpn⟩ := hP p hp
  obtain ⟨hp₁', hp₂', hpn'⟩ := hP p' hp'
  have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
  have hs := hmod.eq_of_abs_lt (by rw [abs_lt]; omega)
  exact near_same_denominator hSδ hδ hpn hpn' hp₂ hs

private theorem span_bound {q : ℕ} (hq : 0 < q) (hS : 0 < S) (hδ : 0 < δ)
    (hSδ : 32 * (S : ℝ) * δ ≤ 1) {x y : ℤ}
    (hx : |(x : ℝ)| ≤ 4 * q * (S : ℝ) * δ) (hy : |(y : ℝ)| ≤ 4 * q * (S : ℝ) * δ) :
    (2 * (⌊1 / (32 * (S : ℝ) * δ)⌋₊ : ℤ) + 1) * (x - y) < (q : ℤ) := by
  let K := ⌊1 / (32 * (S : ℝ) * δ)⌋₊
  have hK : (K : ℝ) * (32 * (S : ℝ) * δ) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hw : (2 * (K : ℝ) + 1) * (8 * (S : ℝ) * δ) < 1 := by nlinarith
  have hxy : (x : ℝ) - y ≤ 8 * q * (S : ℝ) * δ := by
    linarith [(abs_le.mp hx).2, (abs_le.mp hy).1]
  have h : (2 * (K : ℝ) + 1) * ((x : ℝ) - y) < (q : ℝ) := by
    refine (mul_le_mul_of_nonneg_left hxy (by positivity)).trans_lt ?_
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    nlinarith [mul_lt_mul_of_pos_right hw hq']
  change (2 * (K : ℤ) + 1) * (x - y) < (q : ℤ)
  exact_mod_cast h

/-- At small radii the order interval contributes at most a linear error. -/
theorem count_small (hS : 0 < S) (hδ : 0 < δ) (hSδ : 32 * (S : ℝ) * δ ≤ 1)
    (hP : ∀ p ∈ P, S ≤ p.1 ∧ p.1 < 2 * S ∧ Near ξ δ p)
    (hprim : ∀ p ∈ P, Primitive p) :
    (P.card : ℝ) ≤ 1 + 64 * (S : ℝ) ^ 2 * δ := by
  by_cases hcard : P.card ≤ 1
  · exact (show (P.card : ℝ) ≤ 1 by exact_mod_cast hcard).trans
      (le_add_of_nonneg_right (by positivity))
  obtain ⟨z, hz, p, hp, hne⟩ := one_lt_card.mp (lt_of_not_ge hcard)
  obtain ⟨hq₁, hq₂, hzn⟩ := hP z hz
  have hq : 0 < z.1 := hS.trans_le hq₁
  have : NeZero z.1 := ⟨hq.ne'⟩
  have hinj := denom_injective_small hq₁ hSδ hδ hP
  have hdiff : ∃ i, crossError z z i ≠ crossError z p i := by
    by_contra! he
    have hmod := crossError_eq_imp_modEq (hprim z hz) he
    exact hne (hinj hz hp ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod))
  obtain ⟨i, hi⟩ := hdiff
  let K := ⌊1 / (32 * (S : ℝ) * δ)⌋₊
  have herr (u : GridPoint) (hu : u ∈ P) :
      |(crossError z u i : ℝ)| ≤ 4 * z.1 * (S : ℝ) * δ := by
    obtain ⟨_, hu₂, hun⟩ := hP u hu
    have hu' : (u.1 : ℝ) ≤ 2 * (S : ℝ) := by exact_mod_cast hu₂.le
    refine (crossError_bound hzn hun i).trans ?_
    calc
      _ ≤ (z.1 : ℝ) * (2 * S) * (δ + δ) := by gcongr
      _ = _ := by ring
  have hpack := card_mul_translate_le P (fun u => (u.1 : ZMod z.1)) hinj (z.2 i)
    (fun u => crossError z u i) (fun u _ => crossError_mod z u i) hz hp hi K
    (fun u hu w hw => span_bound hq hS hδ hSδ (herr u hu) (herr w hw))
  have hpack' : ((K : ℝ) + 1) * P.card ≤ (z.1 : ℝ) := by exact_mod_cast hpack
  have hK : 1 / (32 * (S : ℝ) * δ) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have hq' : (z.1 : ℝ) ≤ 2 * (S : ℝ) := by exact_mod_cast hq₂.le
  have hfinal : 1 / (32 * (S : ℝ) * δ) * P.card ≤ 2 * (S : ℝ) :=
    (mul_le_mul_of_nonneg_right hK.le (Nat.cast_nonneg _)).trans (hpack'.trans hq')
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at hfinal
  linarith

end Small
end Odd4.Low
