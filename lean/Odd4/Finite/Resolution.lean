module

public import Odd4.Finite.Orbits

/-!
# A suffix with a small exceptional set and controlled modulation orbits

The argument uses only independent coordinate lists and two one-variable
degree bounds. The number N bounds the number of output coordinates. M bounds
both N and the number of parameters in any word family used for counting.
The powers of the field cardinality in the image and fibre bounds cancel.
-/

@[expose] public section

noncomputable section

namespace Odd4.Finite.Box

open Finset Function
open scoped Classical

variable {K Y A Z : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype A]
  [Fintype Z] {N M D : ℕ}

/-- The uniform coefficient for the cost of removing exceptional parameters. -/
def errorCost (M D : ℕ) : ℕ := 4 * (M * (M * (M * (D * 3))))

/-- The coefficient remaining after multiplying maximum fibre size by orbit size. -/
def orbitCost (M D : ℕ) : ℕ := 2 * (D ^ M * D ^ M)

/-- The finite counting data needed for the matrix inequality. -/
def Resolved {T : Type} [Fintype T] [DecidableEq T] (S : Action K Y)
    (w : T → Y) (E : Finset T) (B C W : ℕ) : Prop :=
  (univ \ E).card * Fintype.card K ≤ B * W ∧
  ∀ y, (E.filter fun a ↦ w a = y).card * (S.orbit E w).card ≤ C * W

theorem resolve_at {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    [DecidableEq A] (S : Action K Y) (w : (J → A) → Y)
    (code : Y → Z → K) (hc : Injective code) (j : I → Z)
    (hI : Fintype.card I ≤ M) (hJ : Fintype.card J ≤ M) (hZ : Fintype.card Z ≤ M)
    (hD : ((M+1) * 3 + 1) ^ M ≤ D)
    (ι : A → K) (hι : Injective ι) (hA : Fintype.card K ≤ 2 * Fintype.card A)
    (hi : Independent D (fun x i ↦ code (w x) (j i)))
    (hr : RationalGrid 2 ι (fun x ↦ code (w x)))
    (hline : ∀ y, RationalLine 1 id (fun t ↦ code (S.shift t y)))
    (hlarge : 2 * (M * (M * (D * 1))) ≤ Fintype.card K)
    (hmax : ∀ z, ¬ Independent D (fun x : (J → A) × K ↦
      extend (fun i ↦ code (S.shift x.2 (w x.1)) (j i)) (code (S.shift x.2 (w x.1)) z))) :
    ∃ E : Finset (J → A), Resolved S w E (errorCost M D) (orbitCost M D)
      (Fintype.card K ^ Fintype.card J) := by
  let f (x : J → A) (i : I) := code (w x) (j i)
  have hr' : RationalGrid 2 ι f := fun x z ↦ (hr x z).select j
  obtain ⟨E₀, hE₀, hf⟩ := hi.generic_fibre hr' hι hJ (Nat.le_succ_of_le hI) hD
  obtain ⟨R, hR⟩ := Relations.of_maximal
    (fun x : (J → A) × K ↦ fun i ↦ code (S.shift x.2 (w x.1)) (j i))
    (fun x ↦ code (S.shift x.2 (w x.1))) hmax
  let E := E₀.filter fun x ↦ R.Visible (f x)
  refine ⟨E, ?_, ?_⟩
  · let B := univ.filter fun x ↦ ¬ R.Visible (f x)
    have he : univ \ E ⊆ (univ \ E₀) ∪ B := by
      intro x hx
      simp only [E, mem_sdiff, mem_univ, true_and, mem_filter, not_and] at hx
      by_cases h : x ∈ E₀
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hx h⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _, h⟩)
    have hB : B.card * Fintype.card A ≤
        M * (M * (M * (D * 3)) * Fintype.card (J → A)) := by
      refine (R.count_hidden_grid hi hr' hι).trans ?_
      exact Nat.mul_le_mul hZ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hJ
        (Nat.mul_le_mul hI (Nat.mul_le_mul_left _ (by decide)))))
    have hs := Nat.add_le_add hE₀ hB
    rw [← Nat.add_mul] at hs
    have hcard : Fintype.card (J → A) ≤ Fintype.card K ^ Fintype.card J := by
      rw [Fintype.card_fun]
      exact Nat.pow_le_pow_left (Fintype.card_le_of_injective ι hι) _
    refine le_trans (Nat.mul_le_mul ((card_le_card he).trans (card_union_le _ _)) hA) ?_
    rw [mul_left_comm]
    refine (Nat.mul_le_mul_left 2 hs).trans ?_
    refine le_trans ?_ (Nat.mul_le_mul_left (errorCost M D) hcard)
    unfold errorCost
    exact le_of_eq (by ring)
  · intro y
    have hd : 0 < D := lt_of_lt_of_le (Nat.pow_pos (Nat.succ_pos _)) hD
    have hv : ∀ a ∈ E, R.Visible (fun i ↦ code (w a) (j i)) :=
      fun a ha ↦ (mem_filter.mp ha).2
    have hfit : ∀ a ∈ E, ∀ t, R.Holds (fun i ↦ code (S.shift t (w a)) (j i))
        (code (S.shift t (w a))) := fun a _ t ↦ hR (a,t)
    have hl : 2 * (Fintype.card Z * (Fintype.card I * (D * 1))) ≤ Fintype.card K :=
      le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hZ (Nat.mul_le_mul_right _ hI))) hlarge
    have ho := S.orbit_size E w code hc j R hfit hv hline hl
    have hsub : (E.filter fun a ↦ w a = y) ⊆ E₀.filter (fun a ↦ f a = fun i ↦ code y (j i)) := by
      intro a ha
      obtain ⟨haE, hw⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨(mem_filter.mp haE).1, by simp only [f, hw]⟩
    have hfc := (Nat.mul_le_mul_right _ (card_le_card hsub)).trans (hf (fun i ↦ code y (j i)))
    refine (Nat.mul_le_mul_left _ ho).trans ?_
    rw [show ∀ a b c : ℕ, a * (2 * (b * c)) = 2 * (a * b * c) from fun a b c ↦ by ring]
    refine (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hfc (Nat.pow_le_pow_right hd hZ))).trans_eq ?_
    unfold orbitCost
    ring

/-- The counting theorem for the word family. The index k can vary with the
field and the quadratic, while the two constants depend solely on M and D. -/
theorem resolve_words {J : ℕ → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    [DecidableEq A] [Nonempty A]
    (S : Action K Y) (w : (k : ℕ) → (J k → A) → Y)
    (code : Y → Z → K) (hc : Injective code)
    (hZ : Fintype.card Z ≤ N) (hn : N ≤ M) (hJ : ∀ k ≤ N, Fintype.card (J k) ≤ M)
    (hD : ((M+1) * 3 + 1) ^ M ≤ D)
    (ι : A → K) (hι : Injective ι) (hA : Fintype.card K ≤ 2 * Fintype.card A)
    (hr : ∀ k ≤ N, RationalGrid 2 ι (fun x ↦ code (w k x)))
    (hline : ∀ y, RationalLine 1 id (fun t ↦ code (S.shift t y)))
    (hlarge : 2 * (M * (M * (D * 1))) ≤ Fintype.card K)
    (hsize : (N+1) * (D * 2) + 2 < Fintype.card K)
    (ha : ∀ k ≤ N, ∀ x : (J k → A) × K,
      Approximated (fun a ↦ code (w (k+1) a)) (code (S.shift x.2 (w k x.1)))) :
    ∃ k ≤ N, ∃ E : Finset (J k → A), Resolved S (w k) E (errorCost M D) (orbitCost M D)
      (Fintype.card K ^ Fintype.card (J k)) := by
  have hd : 0 < D := lt_of_lt_of_le (Nat.pow_pos (Nat.succ_pos _)) hD
  obtain ⟨k, hk, I, hI, hdec, j, hi, hindep, hmax⟩ := select_coordinates
    (fun k x ↦ code (w k x)) (fun k x ↦ code (S.shift x.2 (w k x.1))) hZ hd hsize ha
  exact ⟨k, hk, resolve_at S (w k) code hc j (by omega) (hJ k hk) (hZ.trans hn) hD
    ι hι hA hindep (hr k hk) hline hlarge hmax⟩

end Odd4.Finite.Box
