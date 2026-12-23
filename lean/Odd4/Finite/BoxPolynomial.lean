module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

/-!
# Polynomial tests with bounded degree in each variable

The variables are indexed by a finite type I, and an exponent vector is a
function I → Fin (D+1). For the counting argument we need to split off one
variable, pull a test back along a rational curve, and count exceptional values.
Only the one-variable root bound is needed.
-/

@[expose] public section

noncomputable section

namespace Odd4.Finite.Box

open Finset Polynomial

abbrev Powers (I : Type) (D : ℕ) := I → Fin (D + 1)

variable {I A : Type} {K : Type*} [Field K] {D L : ℕ}

/-- Prepend one coordinate. -/
def extend {B : Type*} (x : I → B) (y : B) : Option I → B
  | none => y
  | some i => x i

@[simp] theorem extend_none {B : Type*} (x : I → B) (y : B) : extend x y none = y := rfl

@[simp] theorem extend_some {B : Type*} (x : I → B) (y : B) (i : I) :
    extend x y (some i) = x i := rfl

/-- Coefficients of one power of the extra variable, as a polynomial in the old ones. -/
def part (c : Powers (Option I) D → K) (j : Fin (D+1)) : Powers I D → K :=
  fun α ↦ c (extend α j)

theorem exists_part_ne {c : Powers (Option I) D → K} (hc : c ≠ 0) :
    ∃ j, part c j ≠ 0 := by
  by_contra! h
  apply hc
  funext α
  have he : extend (fun i ↦ α (some i)) (α none) = α := by
    funext i
    cases i <;> rfl
  change c α = 0
  rw [← he]
  exact congrFun (h (α none)) _

variable [Fintype I] [DecidableEq I]

/-- Evaluation of a polynomial having degree at most D in each coordinate. -/
def value (c : Powers I D → K) (x : I → K) : K :=
  ∑ α, c α * ∏ i, (x i) ^ (α i).val

theorem value_sub (c d : Powers I D → K) (x : I → K) :
    value (c - d) x = value c x - value d x := by
  simp only [value, Pi.sub_apply, sub_mul, sum_sub_distrib]

/-- The coordinates of f obey no nontrivial relation of the prescribed degrees. -/
def Independent (D : ℕ) (f : A → I → K) : Prop :=
  ∀ c : Powers I D → K, (∀ a, value c (f a) = 0) → c = 0

theorem Independent.witness {f : A → I → K} (h : Independent D f)
    {c : Powers I D → K} (hc : c ≠ 0) : ∃ x, value c (f x) ≠ 0 := by
  by_contra! he
  exact hc (h _ he)

theorem independent_empty [Nonempty A] (D : ℕ) (f : A → Empty → K) : Independent D f := by
  intro c hc
  obtain ⟨x⟩ := ‹Nonempty A›
  funext α
  have he := hc x
  unfold value at he
  rw [Fintype.sum_unique] at he
  change c α = 0
  convert he using 1
  rw [Fintype.prod_empty, mul_one]
  exact congrArg c (Subsingleton.elim _ _)

theorem dependent_witness {f : A → I → K} (h : ¬ Independent D f) :
    ∃ c : Powers I D → K, c ≠ 0 ∧ ∀ a, value c (f a) = 0 := by
  unfold Independent at h
  push Not at h
  obtain ⟨c, he, hc⟩ := h
  exact ⟨c, hc, he⟩

/-- Specialize the old variables, leaving only the last variable formal. -/
def specialize (c : Powers (Option I) D → K) (x : I → K) : K[X] :=
  ∑ j : Fin (D+1), C (value (part c j) x) * X ^ j.val

theorem degree_specialize (c : Powers (Option I) D → K) (x : I → K) :
    (specialize c x).natDegree ≤ D := by
  refine natDegree_sum_le_of_forall_le _ _ fun j _ ↦ (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  exact Nat.le_of_lt_succ j.isLt

theorem coeff_specialize (c : Powers (Option I) D → K) (x : I → K) (j : Fin (D+1)) :
    (specialize c x).coeff j.val = value (part c j) x := by
  simp only [specialize, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj, sum_ite_eq,
    mem_univ, ite_true]

theorem eval_specialize (c : Powers (Option I) D → K) (x : I → K) (y : K) :
    (specialize c x).eval y = value c (extend x y) := by
  let e : Powers (Option I) D ≃ Fin (D+1) × Powers I D := Equiv.piOptionEquivProd
  unfold specialize value
  rw [eval_finsetSum, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun j ↦ ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, sum_mul]
  refine Fintype.sum_congr _ _ fun α ↦ ?_
  have ha : e.symm (j, α) = extend α j := by
    funext i
    cases i <;> rfl
  rw [Fintype.prod_option, ha]
  change c (extend α j) * (∏ i, x i ^ (α i).val) * y ^ j.val =
    c (extend α j) * (y ^ j.val * ∏ i, x i ^ (α i).val)
  ring

theorem specialize_ne_zero (c : Powers (Option I) D → K) (x : I → K)
    {j : Fin (D+1)} (h : value (part c j) x ≠ 0) :
    specialize c x ≠ 0 := by
  intro he
  exact h (by rw [← coeff_specialize, he, coeff_zero])

section Pullback

/-- A common denominator for a vector of rational functions on a finite curve.
The parameter t is allowed to range over any subset, encoded by ι. -/
def RationalLine (L : ℕ) (ι : A → K) (f : A → I → K) : Prop :=
  ∃ Q : K[X], Q.natDegree ≤ L ∧ (∀ t, Q.eval (ι t) ≠ 0) ∧
    ∀ i, ∃ P : K[X], P.natDegree ≤ L ∧ ∀ t, P.eval (ι t) = Q.eval (ι t) * f t i

/-- Clearing the denominator separately for each output coordinate. -/
def cleared (c : Powers I D → K) (P : I → K[X]) (Q : K[X]) : K[X] :=
  ∑ α, C (c α) * ∏ i, (P i) ^ (α i).val * Q ^ (D - (α i).val)

theorem degree_cleared (c : Powers I D → K) (P : I → K[X]) (Q : K[X])
    (hP : ∀ i, (P i).natDegree ≤ L) (hQ : Q.natDegree ≤ L) :
    (cleared c P Q).natDegree ≤ Fintype.card I * (D * L) := by
  refine natDegree_sum_le_of_forall_le _ _ fun α _ ↦
    (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  refine le_trans (b := ∑ _i : I, D * L) ?_ (by simp)
  refine sum_le_sum fun i _ ↦ natDegree_mul_le.trans ?_
  refine (Nat.add_le_add (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hP i)))
    (natDegree_pow_le.trans (Nat.mul_le_mul_left _ hQ))).trans_eq ?_
  rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt_succ (α i).isLt)]

theorem eval_cleared (c : Powers I D → K) (P : I → K[X]) (Q : K[X])
    (t : K) (y : I → K) (he : ∀ i, (P i).eval t = Q.eval t * y i) :
    (cleared c P Q).eval t = (Q.eval t ^ D) ^ Fintype.card I * value c y := by
  unfold cleared value
  rw [eval_finsetSum, mul_sum]
  refine Fintype.sum_congr _ _ fun α ↦ ?_
  rw [eval_mul, eval_C, eval_prod]
  have hn (i : I) : ((P i) ^ (α i).val * Q ^ (D - (α i).val)).eval t =
      Q.eval t ^ D * y i ^ (α i).val := by
    rw [eval_mul, eval_pow, eval_pow, he, mul_pow, mul_right_comm,
      ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (α i).isLt)]
  simp only [hn, prod_mul_distrib, prod_const, card_univ]
  ring

theorem RationalLine.test {ι : A → K} {f : A → I → K} (h : RationalLine L ι f)
    (c : Powers I D → K) :
    ∃ R : K[X], R.natDegree ≤ Fintype.card I * (D * L) ∧
      ∀ t, R.eval (ι t) = 0 ↔ value c (f t) = 0 := by
  obtain ⟨Q, hQ, hq, hP⟩ := h
  choose P hp he using hP
  refine ⟨cleared c P Q, degree_cleared c P Q hp hQ, fun t ↦ ?_⟩
  rw [eval_cleared c P Q (ι t) (f t) (fun i ↦ he i t)]
  exact mul_eq_zero.trans (or_iff_right (pow_ne_zero _ (pow_ne_zero _ (hq t))))

end Pullback

theorem root_count [Fintype A] [DecidableEq K] {ι : A → K} (hι : Function.Injective ι)
    (P : K[X]) (hP : P ≠ 0) :
    (univ.filter fun a ↦ P.eval (ι a) = 0).card ≤ P.natDegree := by
  classical
  refine le_trans (card_le_card_of_injOn (t := P.roots.toFinset) ι ?_ hι.injOn)
    ((Multiset.toFinset_card_le _).trans (card_roots' _))
  intro a ha
  exact Multiset.mem_toFinset.mpr ((mem_roots hP).mpr (mem_filter.mp ha).2)

theorem RationalLine.zero_count [Fintype A] [DecidableEq K] {ι : A → K} {f : A → I → K}
    (h : RationalLine L ι f) (hι : Function.Injective ι)
    (c : Powers I D → K) (h0 : ∃ t, value c (f t) ≠ 0) :
    (univ.filter fun t ↦ value c (f t) = 0).card ≤ Fintype.card I * (D * L) := by
  obtain ⟨P, hP, he⟩ := h.test c
  obtain ⟨t, ht⟩ := h0
  have hn : P ≠ 0 := fun hP0 ↦ ht ((he t).mp (by rw [hP0, eval_zero]))
  refine le_trans (card_le_card ?_) ((root_count hι P hn).trans hP)
  intro a ha
  exact mem_filter.mpr ⟨mem_univ _, (he a).mpr (mem_filter.mp ha).2⟩

end Odd4.Finite.Box
