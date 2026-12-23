module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Bounds in terms of the scale and a loss parameter

The parameter `B` is always a fixed power of the height parameter `H`.
`Size B R m n x` bounds an integer `x` by `B^m * R^n`. A gap of order
`R/B^m` lets us cancel one power of `R` from a product estimate. All
inequalities here use integers, including the estimates for divided
differences later in the argument.
-/

@[expose] public section

namespace Odd4.Recovery

open Finset

/-- A bound by a monomial in the height loss and the scale. -/
def Size (B R m n : ℕ) (x : ℤ) : Prop :=
  |x| ≤ (B : ℤ) ^ m * (R : ℤ) ^ n

/-- A separation by at least `R/B^m`, with the denominator cleared. -/
def Gap (B R m : ℕ) (x : ℤ) : Prop :=
  (R : ℤ) ≤ (B : ℤ) ^ m * |x|

variable {B R m n k l : ℕ} {x y : ℤ}

lemma Size.of_zero (B R m n : ℕ) : Size B R m n 0 := by
  unfold Size
  rw [abs_zero]
  positivity

lemma Size.enlarge (h : Size B R m n x) (hB : 1 ≤ B) (hm : m ≤ k) : Size B R k n x := by
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact pow_le_pow_right₀ (by exact_mod_cast hB) hm

lemma Size.raise (h : Size B R m n x) (hR : 1 ≤ R) (hn : n ≤ l) : Size B R m l x := by
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact pow_le_pow_right₀ (by exact_mod_cast hR) hn

lemma Size.neg (h : Size B R m n x) : Size B R m n (-x) := by
  simpa only [Size, abs_neg] using h

lemma Size.mul (h : Size B R m n x) (g : Size B R k l y) : Size B R (m+k) (n+l) (x*y) := by
  unfold Size at *
  rw [abs_mul, pow_add, pow_add, mul_mul_mul_comm]
  exact mul_le_mul h g (abs_nonneg _) (by positivity)

lemma Size.sq (h : Size B R m n x) : Size B R (m+m) (n+n) (x ^ 2) := by
  rw [pow_two]
  exact h.mul h

lemma Size.add (h : Size B R m n x) (g : Size B R k n y) (hB : 2 ≤ B) :
    Size B R (max m k + 1) n (x+y) := by
  have hB₁ : 1 ≤ B := by omega
  have hB₂ : (2 : ℤ) ≤ B := by exact_mod_cast hB
  have hx := h.enlarge hB₁ (le_max_left m k)
  have hy := g.enlarge hB₁ (le_max_right m k)
  unfold Size at *
  refine (abs_add_le _ _).trans ((add_le_add hx hy).trans ?_)
  rw [← two_mul, pow_succ, mul_comm _ (B : ℤ), mul_assoc]
  exact mul_le_mul_of_nonneg_right hB₂ (by positivity)

lemma Size.sub (h : Size B R m n x) (g : Size B R k n y) (hB : 2 ≤ B) :
    Size B R (max m k + 1) n (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg hB

lemma Size.of_mul (h : Size B R m n (x * y)) (hy : y ≠ 0) : Size B R m n x := by
  have hy' : 1 ≤ |y| := by have := abs_pos.mpr hy; omega
  unfold Size at h ⊢
  rw [abs_mul] at h
  exact le_trans (le_mul_of_one_le_right (abs_nonneg _) hy') h

lemma Size.of_dvd (h : Size B R m n y) (hd : x ∣ y) (hy : y ≠ 0) : Size B R m n x := by
  obtain ⟨z, rfl⟩ := hd
  exact h.of_mul (right_ne_zero_of_mul hy)

lemma Gap.neg (h : Gap B R m x) : Gap B R m (-x) := by simpa only [Gap, abs_neg] using h

lemma Gap.ne_zero (h : Gap B R m x) (hR : 0 < R) : x ≠ 0 := by
  rintro rfl
  simp [Gap] at h
  omega

lemma Gap.enlarge (h : Gap B R m x) (hB : 1 ≤ B) (hm : m ≤ k) : Gap B R k x := by
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  exact pow_le_pow_right₀ (by exact_mod_cast hB) hm

lemma Gap.cancel (h : Gap B R m y) (hR : 0 < R)
    (g : Size B R k (n+1) (x*y)) : Size B R (m+k) n x := by
  have hR₀ : (0 : ℤ) < R := by exact_mod_cast hR
  unfold Size at g ⊢
  rw [abs_mul] at g
  apply le_of_mul_le_mul_right _ hR₀
  calc
    |x| * R ≤ |x| * ((B : ℤ) ^ m * |y|) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = (B : ℤ) ^ m * (|x| * |y|) := by ring
    _ ≤ (B : ℤ) ^ m * ((B : ℤ) ^ k * (R : ℤ) ^ (n+1)) :=
      mul_le_mul_of_nonneg_left g (by positivity)
    _ = _ := by ring

lemma Gap.force_zero (h : Gap B R m y) (hR : B ^ (m+k) < R)
    (g : Size B R k 0 (x*y)) : x = 0 := by
  by_contra hx
  have hy : Size B R k 0 y := Size.of_mul (by rw [mul_comm]; exact g) hx
  unfold Size at hy
  rw [pow_zero, mul_one] at hy
  have hR' : (B : ℤ) ^ (m+k) < R := by exact_mod_cast hR
  rw [pow_add] at hR'
  exact hR'.not_ge (h.trans (mul_le_mul_of_nonneg_left hy (by positivity)))

lemma Size.abs_le (h : Size B R m 0 x) : |x| ≤ (B : ℤ)^m := by
  simpa only [Size, pow_zero, mul_one] using h

lemma Size.abs_le_one (h : Size B R m 1 x) : |x| ≤ (B : ℤ)^m * R := by
  simpa only [Size, pow_one] using h

lemma Gap.of_le (h : (R : ℤ) ≤ (B : ℤ)^m * x) : Gap B R m x :=
  h.trans (mul_le_mul_of_nonneg_left (le_abs_self x) (by positivity))

/-- Integer interval of radius `M`. -/
def window (M : ℕ) : Finset ℤ := Icc (-(M : ℤ)) (M : ℤ)

@[simp] theorem mem_window {M : ℕ} : x ∈ window M ↔ |x| ≤ (M : ℤ) := by
  rw [window, mem_Icc, abs_le]

theorem card_window (M : ℕ) : (window M).card = 2 * M + 1 := by
  rw [window, Int.card_Icc]
  omega

lemma Size.mem (h : Size B R m 0 x) : x ∈ window (B ^ m) :=
  mem_window.mpr (by rw [Nat.cast_pow]; exact h.abs_le)

lemma Size.mem_one (h : Size B R m 1 x) : x ∈ window (B ^ m * R) :=
  mem_window.mpr (by rw [Nat.cast_mul, Nat.cast_pow]; exact h.abs_le_one)

lemma Size.of_window {M : ℕ} (h : x ∈ window M) (hM : M ≤ B ^ m * R ^ n) :
    Size B R m n x := by
  refine (mem_window.mp h).trans ?_
  exact_mod_cast hM

lemma Size.rescale (h : Size B R (m*k) n x) : Size (B^m) R k n x := by
  simpa only [Size, Nat.cast_pow, pow_mul] using h

lemma Gap.rescale (h : Gap B R (m*k) x) : Gap (B^m) R k x := by
  simpa only [Gap, Nat.cast_pow, pow_mul] using h

lemma pow_le_loss {a b : ℕ} (hB : 1 ≤ B) (h : a ≤ b) : B^a ≤ B^b :=
  Nat.pow_le_pow_right hB h

lemma loss_le {a b : ℕ} (hB : 1 ≤ B) (h : a ≤ b) (hR : B^b ≤ R) : B^a ≤ R :=
  (pow_le_loss hB h).trans hR

lemma loss_lt {a b : ℕ} (hB : 2 ≤ B) (h : a < b) (hR : B^b ≤ R) : B^a < R :=
  lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) h) hR

lemma card_window_mul (hB : 3 ≤ B) (hR : 1 ≤ R) :
    (window (B * R)).card ≤ B^2 * R := by
  rw [card_window, pow_two, mul_assoc]
  have h : 1 ≤ B * R := Nat.mul_pos (by omega) hR
  exact le_trans (show 2 * (B * R) + 1 ≤ 3 * (B * R) by omega)
    (Nat.mul_le_mul_right _ hB)

end Odd4.Recovery
