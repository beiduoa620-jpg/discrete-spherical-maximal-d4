module

public import Odd4.Finite.GoodFibres

/-!
# Extending a family of matrix coordinates

Suppose that V is the value at zero of a rational curve through the next
word family, except at at most two scalar parameters. Every polynomial test
vanishing on the next family vanishes at V once the field is large enough.
We use this to adjoin independent coordinates, stopping within the number
of matrix entries.
-/

@[expose] public section

noncomputable section

namespace Odd4.Finite.Box

open Finset Function Polynomial
open scoped Classical

variable {I Z K A Y : Type} [Field K] {D N : ℕ}

section Coordinates

variable [Fintype I] [DecidableEq I] (hD : 0 < D)

def linearPower (hD : 0 < D) (i : I) : Powers I D :=
  fun j ↦ if j = i then ⟨1, Nat.succ_lt_succ hD⟩ else 0

def linearCoeff (K : Type) [Field K] (hD : 0 < D) (i : I) : Powers I D → K :=
  fun α ↦ if α = linearPower hD i then 1 else 0

theorem value_linearCoeff (i : I) (x : I → K) : value (linearCoeff K hD i) x = x i := by
  simp only [linearCoeff, value, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rw [prod_eq_single i]
  · simp [linearPower]
  · intro j _ hji
    simp [linearPower, hji]
  · simp

theorem Independent.indices {f : A → Z → K} (j : I → Z)
    (hi : Independent D (fun x i ↦ f x (j i))) (hd : 0 < D) : Injective j := by
  intro i l hil
  by_contra hne
  have he := hi (linearCoeff K hd i - linearCoeff K hd l) (fun x ↦ by
    simp only [value_sub, value_linearCoeff, hil, sub_self])
  have hh := sub_eq_zero.mp he
  have hp : linearPower hd i ≠ linearPower hd l := by
    intro e
    have h := congrArg Fin.val (congrFun e i)
    simp [linearPower, hne] at h
  have hz := congrFun hh (linearPower hd i)
  simp [linearCoeff, hp] at hz

end Coordinates

/-- A point at a removable parameter singularity of a family. The numerator has
degree at most two and the common denominator is 1−tX. -/
def Approximated (W : A → Z → K) (v : Z → K) : Prop :=
  ∃ (t : K) (P : Z → K[X]), (∀ i, (P i).natDegree ≤ 2) ∧
    (∀ i, (P i).eval 0 = v i) ∧
    ∀ z : K, z ≠ 0 → z ≠ t⁻¹ → ∃ a, ∀ i, (P i).eval z = (1 - t * z) * W a i

variable [Fintype K] [DecidableEq K]

theorem Approximated.test [Fintype I] [DecidableEq I]
    {W : A → Z → K} {v : Z → K} (h : Approximated W v)
    (j : I → Z) (c : Powers I D → K)
    (hK : Fintype.card I * (D * 2) + 2 < Fintype.card K)
    (hc : ∀ a, value c (fun i ↦ W a (j i)) = 0) : value c (fun i ↦ v (j i)) = 0 := by
  obtain ⟨t, P, hP, h0, he⟩ := h
  let Q : K[X] := 1 - C t * X
  let R := cleared c (fun i ↦ P (j i)) Q
  have hQ : Q.natDegree ≤ 2 := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · rw [natDegree_one]
      decide
    · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; decide)
  have hR : R.natDegree ≤ Fintype.card I * (D * 2) :=
    degree_cleared c _ _ (fun i ↦ hP (j i)) hQ
  have hz : R = 0 := by
    by_contra hn
    let S := univ.filter fun z : K ↦ R.eval z = 0
    have hs : S.card ≤ R.natDegree := root_count (ι := id) injective_id R hn
    have hsub : univ ⊆ S ∪ {0, t⁻¹} := by
      intro z _
      by_cases h : z = 0 ∨ z = t⁻¹
      · exact mem_union_right _ (by simpa only [mem_insert, mem_singleton] using h)
      · obtain ⟨a, ha⟩ := he z (mt Or.inl h) (mt Or.inr h)
        apply mem_union_left
        apply mem_filter.mpr
        refine ⟨mem_univ _, ?_⟩
        have hp (i : I) : (P (j i)).eval z = Q.eval z * W a (j i) := by
          simpa only [Q, eval_sub, eval_one, eval_mul, eval_C, eval_X] using ha (j i)
        unfold R
        rw [eval_cleared _ _ _ _ _ hp, hc, mul_zero]
    have hpair : ({0,t⁻¹} : Finset K).card ≤ 2 :=
      (card_insert_le _ _).trans (by simp)
    have hcard := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_univ] at hcard
    exact (not_lt_of_ge (hcard.trans (Nat.add_le_add (hs.trans hR) hpair))) hK
  have hQ0 : Q.eval 0 = 1 := by simp [Q]
  have hp (i : I) : (P (j i)).eval 0 = Q.eval 0 * v (j i) := by rw [h0, hQ0, one_mul]
  have hf := eval_cleared c (fun i ↦ P (j i)) Q 0 (fun i ↦ v (j i)) hp
  rw [hQ0, one_pow, one_pow, one_mul] at hf
  exact hf.symm.trans (show R.eval 0 = 0 by rw [hz, eval_zero])

section Selection

variable {T : ℕ → Type} (W : (k : ℕ) → T k → Z → K)
  (enlarge : (k : ℕ) → T k × K → Z → K)

theorem independent_next [Fintype I] [DecidableEq I] (k : ℕ) (j : I → Z)
    (hK : Fintype.card I * (D * 2) + 2 < Fintype.card K)
    (h : ∀ x, Approximated (W (k+1)) (enlarge k x))
    (hi : Independent D (fun x i ↦ enlarge k x (j i))) :
    Independent D (fun x i ↦ W (k+1) x (j i)) := by
  intro c hc
  exact hi c (fun x ↦ (h x).test j c hK hc)

/-- Some suffix has length at most N and admits no extra independent coordinate
even when a scalar modulation is adjoined. A list of length k is retained. -/
theorem select_coordinates [Fintype Z] [Nonempty (T 0)]
    (hZ : Fintype.card Z ≤ N) (hd : 0 < D)
    (hK : (N+1) * (D * 2) + 2 < Fintype.card K)
    (h : ∀ k ≤ N, ∀ x, Approximated (W (k+1)) (enlarge k x)) :
    ∃ k ≤ N, ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (j : I → Z),
      Fintype.card I = k ∧ Independent D (fun x i ↦ W k x (j i)) ∧
        ∀ z, ¬ Independent D (fun x ↦ extend (fun i ↦ enlarge k x (j i)) (enlarge k x z)) := by
  by_contra! hf
  have aux (k : ℕ) (hk : k ≤ N+1) :
      ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (j : I → Z),
        Fintype.card I = k ∧ Independent D (fun x i ↦ W k x (j i)) := by
    induction k with
    | zero =>
      exact ⟨Empty, inferInstance, inferInstance, Empty.elim, Fintype.card_empty,
        independent_empty _ _⟩
    | succ k ih =>
      have hkn : k ≤ N := by omega
      obtain ⟨I, hI, hdec, j, hc, hi⟩ := ih (by omega)
      obtain ⟨z, hz⟩ := hf k hkn I hI hdec j hc hi
      have hcard : Fintype.card (Option I) = k + 1 := by rw [Fintype.card_option, hc]
      refine ⟨Option I, inferInstance, inferInstance, extend j z, hcard, ?_⟩
      refine independent_next W enlarge k _ ?_ (h k hkn) ?_
      · rw [hcard]
        exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) _) hK
      · have he (x : T k × K) :
            (fun i ↦ enlarge k x (extend j z i)) =
              extend (fun i ↦ enlarge k x (j i)) (enlarge k x z) := by
          funext i
          cases i <;> rfl
        rw [funext he]
        exact hz
  obtain ⟨I, hI, hdec, j, hc, hi⟩ := aux (N+1) le_rfl
  have hle := (Fintype.card_le_of_injective j (hi.indices j hd)).trans hZ
  omega

end Selection

end Odd4.Finite.Box
