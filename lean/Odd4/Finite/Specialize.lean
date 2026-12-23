module

public import Odd4.Finite.Words
public import Mathlib.FieldTheory.Finite.Basic

/-!
# The modulation as a specialization of the next pair

At a=1/z and b=a−t, multiplying the pair on the right by 1−tz clears the
only remaining denominator. Its value at zero is the shear with parameter t.
This proves the extension hypothesis for the bounded-degree counting lemma.
-/

@[expose] public section

noncomputable section

namespace Odd4.Finite.Word

open Finset Function Polynomial
open Odd4.Finite.Box

variable {K R Z : Type} [Field K] [Ring R] [Algebra K R]

theorem scaled_shift (V U B : R) (z t b : K) (hb : (1 - t * z) * b⁻¹ = z) :
    (1 - t * z) • ((V - z • U) * shear B b⁻¹) =
      V + z • (-(t • V) - U + V * B) + z ^ 2 • (t • U - U * B) := by
  rw [shear, mul_add, mul_one, mul_smul_comm, smul_add, smul_smul, hb]
  simp only [sub_smul, one_smul, smul_sub, sub_mul, smul_mul_assoc, smul_add, smul_neg,
    smul_smul, sq, mul_comm t z, mul_assoc, one_mul]
  abel

theorem scaled_pair (N B y : R) (hN : N * N = 0) (t z : K) (hz : z ≠ 0) (ht : z ≠ t⁻¹) :
    ∃ a b : Kˣ, (1 - t * z) • (y * (backward N B a * forward N B b)) =
      (1 - t * z) • (((y * shear N t) - z • (y * B * shear N t)) * shear B (z⁻¹ - t)⁻¹) := by
  have hb : z⁻¹ - t ≠ 0 := sub_ne_zero.mpr (fun h ↦ ht (by rw [← h, inv_inv]))
  refine ⟨Units.mk0 z⁻¹ (inv_ne_zero hz), Units.mk0 (z⁻¹ - t) hb, ?_⟩
  rw [backward_forward N B hN, Units.val_mk0, Units.val_mk0, inv_inv, sub_sub_cancel,
    ← mul_assoc y, ← mul_assoc y, show shear B (-z) = 1 + (-z) • B by rfl, mul_add, mul_one, mul_smul_comm,
    neg_smul, ← sub_eq_add_neg, sub_mul, smul_mul_assoc]

theorem approximated (N B : R) (hN : N * N = 0) (code : R →ₗ[K] (Z → K))
    (k : ℕ) (x : Tuple Kˣ k) (t : K) :
    Approximated (fun a ↦ code (matrix (K := K) N B (k+1) a))
      (code ((action K N hN).shift t (matrix N B k x))) := by
  let y := matrix N B k x
  let V := y * shear N t
  let U := y * B * shear N t
  let W := -(t • V) - U + V * B
  let T := t • U - U * B
  refine ⟨t, fun i ↦ quadratic (code V i) (code W i) (code T i),
    fun _ ↦ degree_quadratic _ _ _, ?_, ?_⟩
  · intro i
    rw [eval_quadratic, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero, add_zero]
    rfl
  · intro z hz ht
    have hb : z⁻¹ - t ≠ 0 := sub_ne_zero.mpr (fun h ↦ ht (by rw [← h, inv_inv]))
    have hscale : (1 - t * z) * (z⁻¹ - t)⁻¹ = z := by
      rw [← div_eq_mul_inv, div_eq_iff hb, mul_sub, mul_inv_cancel₀ hz, mul_comm z t]
    obtain ⟨a,b,he⟩ := scaled_pair N B y hN t z hz ht
    have hid : (1 - t * z) • matrix N B (k+1) (push x a b) = V + z • W + z ^ 2 • T := by
      rw [matrix_push]
      exact he.trans (scaled_shift V U B z t _ hscale)
    refine ⟨push x a b, fun i ↦ ?_⟩
    have hh := congrArg (fun u ↦ code u i) hid
    simp only [map_smul, map_add, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hh
    rw [eval_quadratic]
    exact hh.symm

/-- Explicit threshold on the test degree at a given word length. -/
def testDegree (N : ℕ) : ℕ := ((2 * N + 1) * 3 + 1) ^ (2 * N)

/-- A sufficient size of the field for one-variable interpolation and the
visible fraction of the modulation orbits. -/
def threshold (N : ℕ) : ℕ :=
  2 * (2 * N * (2 * N * (testDegree N * 1))) + ((N + 1) * (testDegree N * 2) + 2)

theorem counting [Fintype K] [DecidableEq K] [Fintype Z] (N B : R) (hN : N * N = 0)
    (code : R →ₗ[K] (Z → K)) (hc : Injective code) (n : ℕ) (hZ : Fintype.card Z ≤ n)
    (hp : threshold n < Fintype.card K) :
    ∃ k ≤ n, ∃ E : Finset (Tuple Kˣ k),
      Resolved (action K N hN) (matrix (K := K) N B k) E (errorCost (2*n) (testDegree n))
        (orbitCost (2*n) (testDegree n)) (Fintype.card K ^ (k * 2)) := by
  have hJ (k : ℕ) (hk : k ≤ n) : Fintype.card (Index k) ≤ 2 * n := by
    rw [card_index]
    omega
  have hA : Fintype.card K ≤ 2 * Fintype.card Kˣ := by
    rw [Fintype.card_units]
    have : 1 < Fintype.card K := Fintype.one_lt_card
    omega
  unfold threshold at hp
  obtain ⟨k,hk,E,hE⟩ := resolve_words (J := Index) (action K N hN) (matrix (K := K) N B)
    code hc hZ (show n ≤ 2*n by omega) hJ (D := testDegree n) le_rfl
    (fun a : Kˣ ↦ (a : K)) Units.val_injective hA (fun k _ ↦ matrix_grid N B code k)
    (action_line N hN code) (by omega) (by omega)
    (fun k _ x ↦ approximated N B hN code k x.1 x.2)
  rw [card_index] at hE
  exact ⟨k,hk,E,hE⟩

end Odd4.Finite.Word
