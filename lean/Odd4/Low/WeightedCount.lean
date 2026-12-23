module

public import Odd4.Low.Count
public import Odd4.Low.Summation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Summing weights near rational vectors

The finite form makes the estimates applicable to the Fourier transform
on a large finite quotient. The decay is expressed in a variable `d i`
which may be any nonnegative upper bound for the scaled distance. The
number of frequencies in the ball of radius `k` costs at most `k^4`,
so six powers of decay suffice.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset

theorem Near.mono {ξ : Fin 4 → ℝ} {δ ε : ℝ} {p : GridPoint}
    (hp : Near ξ δ p) (he : δ ≤ ε) : Near ξ ε p :=
  fun i => (hp i).trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))

variable {ι : Type*} {P : Finset ι} {A L : ℝ} {ξ : Fin 4 → ℝ}

theorem sum_shells (d w : ι → ℝ) {N : ℝ} (hA : 0 ≤ A) (hN : 0 ≤ N)
    (hd : ∀ i ∈ P, 0 ≤ d i)
    (hw : ∀ i ∈ P, w i ≤ A / (1 + d i) ^ 6)
    (hcount : ∀ k : ℕ, 1 ≤ k → ((P.filter fun i => d i ≤ k).card : ℝ) ≤ N * (k : ℝ) ^ 4) :
    ∑ i ∈ P, w i ≤ 2 * N * A := by
  let s (i : ι) := ⌊d i⌋₊ + 1
  let D := P.sup s
  have hmaps (i) (hi : i ∈ P) : s i ∈ Icc 1 D :=
    mem_Icc.mpr ⟨Nat.succ_pos _, le_sup hi⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hinner (k : ℕ) (hk : k ∈ Icc 1 D) :
      (∑ i ∈ P with s i = k, w i) ≤ N * A * (1 / (k : ℝ) ^ 2) := by
    have hk₁ := (mem_Icc.mp hk).1
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk₁
    have hsub : (P.filter fun i => s i = k) ⊆ (P.filter fun i => d i ≤ k) := by
      intro i hi
      obtain ⟨hiP, he⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨hiP, ?_⟩
      rw [← he, show s i = ⌊d i⌋₊ + 1 by rfl, Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one (d i)).le
    have hcard : ((P.filter fun i => s i = k).card : ℝ) ≤ N * (k : ℝ) ^ 4 :=
      (Nat.cast_le.mpr (card_le_card hsub)).trans (hcount k hk₁)
    calc
      _ ≤ ∑ _i ∈ P.filter (fun i => s i = k), A / (k : ℝ) ^ 6 := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨hiP, he⟩ := mem_filter.mp hi
        refine (hw i hiP).trans (div_le_div_of_nonneg_left hA (by positivity)
          (pow_le_pow_left₀ hk'.le ?_ 6))
        rw [← he, show s i = ⌊d i⌋₊ + 1 by rfl, Nat.cast_add, Nat.cast_one, add_comm]
        exact add_le_add_right (Nat.floor_le (hd i hiP)) _
      _ ≤ N * (k : ℝ) ^ 4 * (A / (k : ℝ) ^ 6) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by field_simp
  refine (sum_le_sum hinner).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_inv_sq_le D) (by positivity : 0 ≤ N * A)).trans_eq ?_
  ring

/-- A single grid, with no restriction on the order or on the ratio `q/L`. -/
theorem sum_grid_weight {q : ℕ} (p : ι → GridPoint) (d w : ι → ℝ)
    (hL : 0 < L) (hA : 0 ≤ A) (hinj : Set.InjOn p P)
    (hp : ∀ i ∈ P, (p i).1 = q ∧ Near ξ (d i / L) (p i))
    (hd : ∀ i ∈ P, 0 ≤ d i) (hw : ∀ i ∈ P, w i ≤ A / (1 + d i) ^ 6) :
    ∑ i ∈ P, w i ≤ 2 * (2 * q / L + 5) ^ 4 * A := by
  classical
  refine sum_shells d w hA (by positivity) hd hw ?_
  intro k hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let F := P.filter (fun i => d i ≤ k)
  have hF : Set.InjOn p F := hinj.mono (filter_subset _ _)
  have hmem (z : GridPoint) (hz : z ∈ F.image p) :
      z.1 ∈ ({q} : Finset ℕ) ∧ z.1 ≤ q ∧ Near ξ (k / L) z := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    obtain ⟨hiP, hi'⟩ := mem_filter.mp hi
    obtain ⟨he, hn⟩ := hp i hiP
    exact ⟨mem_singleton.mpr he, he.le, hn.mono (div_le_div_of_nonneg_right hi' hL.le)⟩
  have hc := count_grid (by positivity) hmem
  rw [card_singleton, Nat.cast_one, one_mul, card_image_of_injOn hF] at hc
  refine hc.trans ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [mul_div_assoc', add_mul, div_mul_eq_mul_div]
  linarith

/-- A dyadic interval of orders. The indexing set need only be finite and
inject into the primitive vectors, so this also applies to selected centres. -/
theorem sum_primitive_weight {S : ℕ} (p : ι → GridPoint) (d w : ι → ℝ)
    (hS : 0 < S) (hL : 0 < L) (hSL : (S : ℝ) ≤ 2 * L)
    (hA : 0 ≤ A) (hinj : Set.InjOn p P)
    (hp : ∀ i ∈ P, S ≤ (p i).1 ∧ (p i).1 < 2 * S ∧ Near ξ (d i / L) (p i))
    (hprim : ∀ i ∈ P, Primitive (p i))
    (hd : ∀ i ∈ P, 0 ≤ d i) (hw : ∀ i ∈ P, w i ≤ A / (1 + d i) ^ 6) :
    ∑ i ∈ P, w i ≤ 2 * (1 + 556875 * (S : ℝ) ^ 2 / L) * A := by
  classical
  refine sum_shells d w hA (by positivity) hd hw ?_
  intro k hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0 : ℝ) < k := zero_lt_one.trans_le hk'
  let F := P.filter (fun i => d i ≤ k)
  have hF : Set.InjOn p F := hinj.mono (filter_subset _ _)
  have hmem (z : GridPoint) (hz : z ∈ F.image p) :
      S ≤ z.1 ∧ z.1 < 2 * S ∧ Near ξ (k / L) z := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    obtain ⟨hiP, hi'⟩ := mem_filter.mp hi
    obtain ⟨he, he', hn⟩ := hp i hiP
    exact ⟨he, he', hn.mono (div_le_div_of_nonneg_right hi' hL.le)⟩
  have hpr (z : GridPoint) (hz : z ∈ F.image p) : Primitive z := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    exact hprim i (mem_filter.mp hi).1
  have hc := count_nearby hS (by positivity) hmem hpr
  rw [card_image_of_injOn hF] at hc
  have hrad : 1 + S * ((k : ℝ) / L) ≤ 3 * k := by
    have hs : (S : ℝ) / L ≤ 2 := (div_le_iff₀ hL).mpr hSL
    rw [← mul_div_assoc, ← div_mul_eq_mul_div]
    nlinarith [mul_le_mul_of_nonneg_right hs hkp.le]
  refine hc.trans ?_
  calc
    _ ≤ (k : ℝ) ^ 4 + 20625 * (S : ℝ) ^ 2 * (k / L) * (3 * (k : ℝ)) ^ 3 :=
      add_le_add (one_le_pow₀ hk') (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hrad 3) (by positivity))
    _ = _ := by ring

end Odd4.Low
