module

public import Odd4.Finite.BoxPolynomial

/-!
# Zeros and sampling on a product of finite sets

Suppose that every coordinate line on which a function is nonzero somewhere
has at most B zeros. Starting at one nonzero value, replace coordinates one at
a time. At each replacement at most B values can create a new zero. The same
procedure finds a nonzero value on any sampling grid of width at least B+1.
-/

@[expose] public section

noncomputable section

namespace Odd4.Finite.Box

open Finset Function

variable {J A : Type} [DecidableEq J] [Fintype A] {K : Type*} [Field K] [DecidableEq K]
  {B : ℕ}

/-- A bound for zeros on coordinate lines which do not vanish identically. -/
def Sparse (B : ℕ) (f : (J → A) → K) : Prop :=
  ∀ x, f x ≠ 0 → ∀ j, (univ.filter fun t ↦ f (update x j t) = 0).card ≤ B

variable [Fintype J]

def exchange (j : J) : Equiv.Perm ((J → A) × A) where
  toFun v := (update v.1 j v.2, v.1 j)
  invFun v := (update v.1 j v.2, v.1 j)
  left_inv := by
    rintro ⟨y,t⟩
    simp only [update_idem, update_eq_self, update_self]
  right_inv := by
    rintro ⟨y,t⟩
    simp only [update_idem, update_eq_self, update_self]

theorem sum_update (j : J) (g : (J → A) → ℕ) :
    (∑ y, g y) * Fintype.card A = ∑ y, ∑ t : A, g (update y j t) := by
  have he := Equiv.sum_comp (exchange j) (fun v ↦ g v.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  rw [← show (∑ y : J → A, ∑ _ : A, g y) = (∑ y, g y) * Fintype.card A by
        simp only [sum_const, card_univ, smul_eq_mul, ← sum_mul, mul_comm (Fintype.card A)]]
  exact he.symm

def replaceOn (x : J → A) (S : Finset J) (y : J → A) : J → A :=
  fun i ↦ if i ∈ S then y i else x i

omit [Fintype A] [Fintype J] in
theorem replaceOn_empty (x y : J → A) : replaceOn x ∅ y = x := by
  funext i
  simp [replaceOn]

omit [Fintype A] in
theorem replaceOn_univ (x y : J → A) : replaceOn x univ y = y := by
  funext i
  simp [replaceOn]

omit [Fintype A] [Fintype J] in
theorem replaceOn_insert (x y : J → A) (S : Finset J) (j : J) (t : A) :
    replaceOn x (insert j S) (update y j t) = update (replaceOn x S y) j t := by
  funext i
  by_cases h : i = j
  · subst i
    simp [replaceOn]
  · simp [replaceOn, h]

theorem Sparse.count {f : (J → A) → K} (hf : Sparse B f) (h0 : ∃ x, f x ≠ 0) :
    (univ.filter fun y ↦ f y = 0).card * Fintype.card A ≤
      Fintype.card J * B * Fintype.card (J → A) := by
  obtain ⟨x, hx⟩ := h0
  let z (S : Finset J) (y : J → A) := if f (replaceOn x S y) = 0 then (1 : ℕ) else 0
  have bound (S : Finset J) :
      (∑ y, z S y) * Fintype.card A ≤ S.card * B * Fintype.card (J → A) := by
    induction S using Finset.induction_on with
    | empty => simp [z, replaceOn_empty, hx]
    | @insert j S hj ih =>
      have step (y : J → A) :
          (∑ t, z (insert j S) (update y j t)) ≤ z S y * Fintype.card A + B := by
        simp only [z, replaceOn_insert, sum_boole, Nat.cast_id]
        by_cases hy : f (replaceOn x S y) = 0
        · rw [ite_eq_left hy, one_mul]
          exact (card_le_univ _).trans (Nat.le_add_right _ _)
        · rw [ite_eq_right hy, zero_mul, zero_add]
          exact hf _ hy j
      rw [sum_update j, card_insert_of_notMem hj]
      refine (sum_le_sum (s := univ) fun y _ ↦ step y).trans ?_
      rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, smul_eq_mul]
      refine (Nat.add_le_add_right ih _).trans_eq ?_
      ring
  simpa only [z, replaceOn_univ, sum_boole, Nat.cast_id, card_univ] using
    bound univ

theorem Sparse.sample {f : (J → A) → K} (hf : Sparse B f) (h0 : ∃ x, f x ≠ 0)
    (S : Finset A) (hS : S = univ ∨ B < S.card) :
    ∃ x : J → S, f (fun i ↦ x i) ≠ 0 := by
  have hs (T : Finset J) : ∃ x, f x ≠ 0 ∧ ∀ j ∈ T, x j ∈ S := by
    induction T using Finset.induction_on with
    | empty =>
      obtain ⟨x, hx⟩ := h0
      exact ⟨x, hx, by simp⟩
    | @insert i T hi ih =>
      obtain ⟨x, hx, hT⟩ := ih
      have ht : ∃ t ∈ S, f (update x i t) ≠ 0 := by
        rcases hS with rfl | hcard
        · exact ⟨x i, mem_univ _, by rwa [update_eq_self]⟩
        · by_contra! h
          have hsub : S ⊆ univ.filter (fun t ↦ f (update x i t) = 0) :=
            fun t hm ↦ mem_filter.mpr ⟨mem_univ _, h t hm⟩
          exact (not_lt_of_ge ((card_le_card hsub).trans (hf x hx i))) hcard
      obtain ⟨t, htm, hne⟩ := ht
      refine ⟨update x i t, hne, fun j hj ↦ ?_⟩
      rcases mem_insert.mp hj with rfl | h
      · simpa only [update_self] using htm
      · rw [update_of_ne (show j ≠ i from fun e ↦ hi (e ▸ h))]
        exact hT j h
  obtain ⟨x, hx, hm⟩ := hs univ
  exact ⟨fun i ↦ ⟨x i, hm i (mem_univ _)⟩, hx⟩

section Rational

variable {I : Type} [Fintype I] [DecidableEq I] {ι : A → K} {L D : ℕ}
  {f : (J → A) → I → K}

/-- Bounded-degree rational dependence on each input parameter separately. -/
def RationalGrid (L : ℕ) (ι : A → K) (f : (J → A) → I → K) : Prop :=
  ∀ x j, RationalLine L ι (fun t ↦ f (update x j t))

omit [Fintype J] in
theorem RationalGrid.test (hr : RationalGrid L ι f) (hι : Function.Injective ι)
    (c : Powers I D → K) :
    Sparse (Fintype.card I * (D * L)) (fun x ↦ value c (f x)) := by
  intro x hx j
  exact (hr x j).zero_count hι c ⟨x j, by rwa [update_eq_self]⟩

theorem Independent.sample_bound [Fintype K] (hi : Independent D f)
    (hr : RationalGrid L ι f) (hι : Function.Injective ι) :
    (D + 1) ^ Fintype.card I ≤ (Fintype.card I * (D * L) + 1) ^ Fintype.card J := by
  classical
  let B := Fintype.card I * (D * L)
  obtain ⟨S, hS, hcard⟩ : ∃ S : Finset A, (S = univ ∨ B < S.card) ∧ S.card ≤ B + 1 := by
    by_cases h : (univ : Finset A).card ≤ B + 1
    · exact ⟨univ, Or.inl rfl, h⟩
    · obtain ⟨S, _, hS⟩ := exists_subset_card_eq (le_of_not_ge h)
      exact ⟨S, Or.inr (by omega), hS.le⟩
  let E (c : Powers I D → K) (x : J → S) := value c (f fun i ↦ x i)
  have hinj : Function.Injective E := by
    intro c d hcd
    by_contra hne
    obtain ⟨x, hx⟩ := (hr.test hι (c - d)).sample
      (hi.witness (sub_ne_zero.mpr hne)) S hS
    exact hx (by rw [value_sub]; exact sub_eq_zero.mpr (congrFun hcd x))
  have h := Fintype.card_le_of_injective E hinj
  simp only [Powers, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at h
  exact ((Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp h).trans
    (Nat.pow_le_pow_left hcard _)

/-- Taking D large enough makes the independent families no longer than the
parameter list. The constant is independent of the field size. -/
theorem Independent.card_le [Fintype K] (hi : Independent D f) (hr : RationalGrid L ι f)
    (hι : Function.Injective ι) (hD : (Fintype.card I * L + 1) ^ Fintype.card J ≤ D) :
    Fintype.card I ≤ Fintype.card J := by
  by_contra! h
  have hmul : Fintype.card I * (D * L) + 1 ≤ (D + 1) * (Fintype.card I * L + 1) := by
    rw [show (D + 1) * (Fintype.card I * L + 1) =
      Fintype.card I * (D * L) + 1 + (D + Fintype.card I * L) by ring]
    exact Nat.le_add_right _ _
  have h' := (hi.sample_bound hr hι).trans (Nat.pow_le_pow_left hmul _)
  rw [mul_pow] at h'
  have hlo := Nat.pow_le_pow_right (show D + 1 > 0 by omega) h
  rw [pow_succ] at hlo
  exact (not_lt_of_ge (hlo.trans h')) (Nat.mul_lt_mul_of_pos_left
    (Nat.lt_succ_of_le hD) (Nat.pow_pos (by omega)))

end Rational

end Odd4.Finite.Box
