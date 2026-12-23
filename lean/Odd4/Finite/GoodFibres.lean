module

public import Odd4.Finite.Relations

/-!
# Generic fibres of a rational family

Starting from independent output coordinates, adjoin input coordinates as
long as independence persists. Every such step costs at most a factor |K| in
the final fibre cardinality. At the terminal list each input coordinate is
a root of a polynomial over that list, and the sampling bound ensures that
the terminal list has length at most the number of inputs.
-/

@[expose] public section

noncomputable section

namespace Odd4.Finite.Box

open Finset Polynomial Function
open scoped Classical

variable {I J A Z K : Type} [Field K] {L D M : ℕ}

theorem RationalLine.select {f : A → I → K} {ι : A → K} (h : RationalLine L ι f)
    (j : Z → I) : RationalLine L ι (fun t i ↦ f t (j i)) := by
  obtain ⟨Q, hQ, hq, he⟩ := h
  exact ⟨Q, hQ, hq, fun i ↦ he (j i)⟩

theorem RationalLine.with_parameter {f : A → I → K} {ι : A → K} (h : RationalLine L ι f) :
    RationalLine (L + 1) ι (fun t ↦ extend (f t) (ι t)) := by
  obtain ⟨Q, hQ, hq, he⟩ := h
  refine ⟨Q, Nat.le_succ_of_le hQ, hq, ?_⟩
  rintro (_ | i)
  · exact ⟨Q * X, natDegree_mul_le.trans (by rw [natDegree_X]; omega),
      fun t ↦ by simp only [eval_mul, eval_X, extend_none]⟩
  · obtain ⟨P, hp, he⟩ := he i
    exact ⟨P, Nat.le_succ_of_le hp, he⟩

variable [DecidableEq J] {ι : A → K} {f : (J → A) → I → K}

/-- Keep the parameter itself as one of the outputs in every line test. -/
def Augmented (L : ℕ) (ι : A → K) (f : (J → A) → I → K) : Prop :=
  ∀ x j, RationalLine L ι (fun t ↦ extend (f (update x j t)) (ι t))

theorem RationalGrid.augmented (h : RationalGrid L ι f) : Augmented (L+1) ι f :=
  fun x j ↦ (h x j).with_parameter

theorem Augmented.grid (h : Augmented L ι f) : RationalGrid L ι f :=
  fun x j ↦ (h x j).select some

theorem Augmented.extend_input (h : Augmented L ι f) (k : J) :
    Augmented L ι (fun x ↦ extend (f x) (ι (x k))) := by
  intro x j
  obtain ⟨Q, hQ, hq, he⟩ := h x j
  refine ⟨Q, hQ, hq, ?_⟩
  rintro (_ | (_ | i))
  · exact he none
  · by_cases hkj : k = j
    · subst k
      simp only [extend_some, extend_none, update_self]
      exact he none
    · refine ⟨Q * C (ι (x k)), natDegree_mul_le.trans ?_, ?_⟩
      · simpa only [natDegree_C, add_zero] using hQ
      · intro t
        simp only [eval_mul, eval_C, extend_some, extend_none, update_of_ne hkj]
  · exact he (some i)

variable [Fintype I] [DecidableEq I] [Fintype J] [Fintype A] [Fintype K] [DecidableEq K]

theorem Independent.length_le (hi : Independent D f) (h : Augmented L ι f)
    (hι : Injective ι) (hJ : Fintype.card J ≤ M) (hI : Fintype.card I ≤ M + 1)
    (hD : ((M+1) * L + 1) ^ M ≤ D) : Fintype.card I ≤ Fintype.card J := by
  refine hi.card_le h.grid hι (le_trans ?_ hD)
  exact (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_right L hI) 1) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) hJ)

omit [DecidableEq J] [DecidableEq I] [Fintype J] [Fintype A] in
theorem fibre_project (j : J) (f : (J → A) → I → K) (ι : A → K)
    (E : Finset (J → A)) (C₀ : ℕ)
    (h : ∀ v, (E.filter fun x ↦ extend (f x) (ι (x j)) = v).card *
      Fintype.card K ^ Fintype.card (Option I) ≤ C₀) (y : I → K) :
    (E.filter fun x ↦ f x = y).card * Fintype.card K ^ Fintype.card I ≤ C₀ := by
  let S := E.filter fun x ↦ f x = y
  have h₁ (t : K) :
      (S.filter fun x ↦ ι (x j) = t).card * Fintype.card K ^ Fintype.card (Option I) ≤ C₀ := by
    refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (h (extend y t))
    intro x hx
    obtain ⟨hxS, hxj⟩ := mem_filter.mp hx
    obtain ⟨hxE, hxf⟩ := mem_filter.mp hxS
    exact mem_filter.mpr ⟨hxE, by rw [hxf, hxj]⟩
  have h₂ := sum_le_sum (s := univ) fun t _ ↦ h₁ t
  have hfib : (∑ t, (S.filter fun x ↦ ι (x j) = t).card) = S.card := by
    simpa only [sum_const, smul_eq_mul, mul_one] using
      sum_fiberwise S (fun x ↦ ι (x j)) (fun _ ↦ 1 : (J → A) → ℕ)
  rw [← sum_mul, hfib, sum_const, card_univ, smul_eq_mul, Fintype.card_option,
    pow_succ, ← mul_assoc, mul_comm (Fintype.card K) C₀] at h₂
  exact le_of_mul_le_mul_right h₂ Fintype.card_pos

theorem Independent.generic_fibre_aux [DecidableEq A] (k : ℕ) (hi : Independent D f) (hr : Augmented L ι f)
    (hι : Injective ι) (hJ : Fintype.card J ≤ M) (hI : Fintype.card I ≤ Fintype.card J)
    (hk : Fintype.card J < Fintype.card I + k) (hD : ((M+1) * L + 1) ^ M ≤ D) :
    ∃ E : Finset (J → A),
      (univ \ E).card * Fintype.card A ≤ M * (M * (M * (D * L)) * Fintype.card (J → A)) ∧
      ∀ v, (E.filter fun x ↦ f x = v).card * Fintype.card K ^ Fintype.card I ≤
        D ^ M * Fintype.card K ^ Fintype.card J := by
  induction k generalizing I with
  | zero => omega
  | succ k ih =>
    by_cases he : ∃ j, Independent D (fun x ↦ extend (f x) (ι (x j)))
    · obtain ⟨j, hj⟩ := he
      have hI' : Fintype.card (Option I) ≤ Fintype.card J :=
        hj.length_le (hr.extend_input j) hι hJ (by rw [Fintype.card_option]; omega) hD
      have hk' : Fintype.card J < Fintype.card (Option I) + k := by
        rw [Fintype.card_option]
        omega
      obtain ⟨E, hE, hF⟩ := ih hj (hr.extend_input j) hI' hk'
      exact ⟨E, hE, fibre_project j f ι E _ hF⟩
    · push Not at he
      let g (x : J → A) (j : J) := ι (x j)
      obtain ⟨R, hR⟩ := Relations.of_maximal f g he
      let E := univ.filter fun x ↦ R.Visible (f x)
      have hg : Injective g := fun x y h ↦ funext fun j ↦ hι (congrFun h j)
      refine ⟨E, ?_, ?_⟩
      · have heq : univ \ E = univ.filter fun x ↦ ¬ R.Visible (f x) := by
          ext
          simp [E]
        rw [heq]
        refine (R.count_hidden_grid hi hr.grid hι).trans ?_
        exact Nat.mul_le_mul hJ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hJ
          (Nat.mul_le_mul_right _ (hI.trans hJ))))
      · intro v
        have hcard : (E.filter fun x ↦ f x = v).card ≤ D ^ Fintype.card J := by
          refine R.card_fibre _ g hg v fun x hx ↦ ?_
          obtain ⟨hxE, hv⟩ := mem_filter.mp hx
          rw [← hv]
          exact ⟨(mem_filter.mp hxE).2, hR x⟩
        have hd : 0 < D := lt_of_lt_of_le (Nat.pow_pos (Nat.succ_pos _)) hD
        exact Nat.mul_le_mul (hcard.trans (Nat.pow_le_pow_right hd hJ))
          (Nat.pow_le_pow_right Fintype.card_pos hI)

/-- An effective generic fibre bound obtained from independent outputs. -/
theorem Independent.generic_fibre [DecidableEq A] (hi : Independent D f) (hr : RationalGrid L ι f)
    (hι : Injective ι) (hJ : Fintype.card J ≤ M) (hI : Fintype.card I ≤ M + 1)
    (hD : ((M+1) * (L+1) + 1) ^ M ≤ D) :
    ∃ E : Finset (J → A),
      (univ \ E).card * Fintype.card A ≤ M * (M * (M * (D * (L+1))) * Fintype.card (J → A)) ∧
      ∀ v, (E.filter fun x ↦ f x = v).card * Fintype.card K ^ Fintype.card I ≤
        D ^ M * Fintype.card K ^ Fintype.card J :=
  hi.generic_fibre_aux (Fintype.card J + 1) hr.augmented hι hJ
    (hi.length_le hr.augmented hι hJ hI hD) (by omega) hD

end Odd4.Finite.Box
