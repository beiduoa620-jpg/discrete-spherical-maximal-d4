module

public import Odd4.Averages
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Truncating an ℓᵖ input at a positive height

Averages are contractions for the pointwise supremum norm. If an average
of f exceeds 2t in modulus, the average of the part above t exceeds t.
Only this latter input is passed to the weak (2,2) estimate.
-/

@[expose] public section

noncomputable section

namespace Odd4

open Finset

/-- Strong type with C bounding the p-th power of the norm. -/
def StrongP (A : ℕ → Prop) (p C : ℝ) : Prop :=
  ∀ f : Point → ℂ, Summable (fun y ↦ ‖f y‖ ^ p) →
    Summable (fun x ↦ maximal A f x ^ p) ∧
    (∑' x, maximal A f x ^ p) ≤ C * ∑' y, ‖f y‖ ^ p

namespace Strong

variable {A : ℕ → Prop} {f : Point → ℂ} {p t C : ℝ}

/-- Values strictly above the truncation height. -/
def high (f : Point → ℂ) (t : ℝ) (x : Point) : ℂ := if t < ‖f x‖ then f x else 0

theorem high_sq (f : Point → ℂ) (t : ℝ) (x : Point) :
    ‖high f t x‖ ^ 2 = if t < ‖f x‖ then ‖f x‖ ^ 2 else 0 := by
  unfold high
  split <;> simp

theorem rpow_split (hp : 2 < p) {a : ℝ} (ha : 0 ≤ a) :
    a ^ p = a ^ (p-2) * a ^ 2 := by
  rw [← Real.rpow_two, ← Real.rpow_add_of_nonneg ha (by linarith) (by norm_num), sub_add_cancel]

theorem high_le (hp : 2 < p) (ht : 0 < t) (f : Point → ℂ) (y : Point) :
    t ^ (p-2) * ‖high f t y‖ ^ 2 ≤ ‖f y‖ ^ p := by
  rw [high_sq]
  split
  · next hy =>
    rw [rpow_split hp (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht.le hy.le (by linarith)) (sq_nonneg _)
  · rw [mul_zero]
    exact Real.rpow_nonneg (norm_nonneg _) _

theorem high_summable (hp : 2 < p) (ht : 0 < t)
    (hf : Summable (fun y ↦ ‖f y‖ ^ p)) : Summable (fun y ↦ ‖high f t y‖ ^ 2) := by
  apply summable_of_sum_le (c := (∑' y, ‖f y‖ ^ p) / t ^ (p-2)) (fun _ ↦ sq_nonneg _)
  intro E
  rw [le_div_iff₀ (Real.rpow_pos_of_pos ht _), mul_comm, mul_sum]
  exact (sum_le_sum fun y _ ↦ high_le hp ht f y).trans
    (hf.sum_le_tsum E (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))

theorem bdd_avg (A : ℕ → Prop) (hp : 2 < p)
    (hf : Summable (fun y ↦ ‖f y‖ ^ p)) (x : Point) :
    BddAbove (Set.range fun n : {n // A n} ↦ ‖avg n.val f x‖) := by
  refine ⟨1 + ∑' y, ‖f y‖ ^ p, ?_⟩
  rintro _ ⟨n,rfl⟩
  refine (norm_avg_le _ _ _).trans (avgR_le ?_ _ _)
  intro y
  by_cases h : 1 ≤ ‖f y‖
  · refine (Real.self_le_rpow_of_one_le h (show 1 ≤ p by linarith)).trans ?_
    exact (hf.le_tsum y (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).trans
      (le_add_of_nonneg_left zero_le_one)
  · exact (le_of_not_ge h).trans (le_add_of_nonneg_right
      (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _))

theorem avg_le_maximal (hp : 2 < p) (hf : Summable (fun y ↦ ‖f y‖ ^ p))
    {n : ℕ} (hn : A n) (x : Point) : ‖avg n f x‖ ≤ maximal A f x :=
  le_ciSup (bdd_avg A hp hf x) ⟨n,hn⟩

theorem maximal_nonneg (hA : ∃ n, A n) (hp : 2 < p)
    (hf : Summable (fun y ↦ ‖f y‖ ^ p)) (x : Point) : 0 ≤ maximal A f x := by
  obtain ⟨n,hn⟩ := hA
  exact (norm_nonneg _).trans (avg_le_maximal hp hf hn x)

theorem maximal_mono {B : ℕ → Prop} (hA : ∃ n, A n) (h : ∀ n, A n → B n)
    (hp : 2 < p) (hf : Summable (fun y ↦ ‖f y‖ ^ p)) (x : Point) :
    maximal A f x ≤ maximal B f x := by
  let : Nonempty {n // A n} := ⟨⟨hA.choose,hA.choose_spec⟩⟩
  exact ciSup_le fun n ↦ avg_le_maximal hp hf (h n n.property) x

theorem high_witness (ht : 0 < t) (n : ℕ) (x : Point) (h : 2*t < ‖avg n f x‖) :
    t < ‖avg n (high f t) x‖ := by
  have hsmall (y : Point) : ‖f y - high f t y‖ ≤ t := by
    unfold high
    split
    · simpa using ht.le
    · next hz => simpa using le_of_not_gt hz
  have hdiff : ‖avg n f x - avg n (high f t) x‖ ≤ t := by
    have he : avg n f x - avg n (high f t) x = avg n (fun y ↦ f y - high f t y) x := by
      simp only [avg, sum_sub_distrib, sub_div]
    rw [he]
    exact (norm_avg_le _ _ _).trans (avgR_le hsmall _ _)
  linarith [norm_sub_norm_le (avg n f x) (avg n (high f t) x)]

/-- Weak (2,2) applied at height t after cutting the input at that same height. -/
theorem level_test (h : Weak22 A C) (hA : ∃ n, A n) (hp : 2 < p)
    (hf : Summable (fun y ↦ ‖f y‖ ^ p)) (ht : 0 < t) (E : Finset Point)
    (he : ∀ x ∈ E, 2*t < maximal A f x) :
    t ^ 2 * E.card ≤ C * ∑' y, ‖high f t y‖ ^ 2 := by
  have hhigh := high_summable hp ht hf
  let T := {x | t < maximal A (high f t) x}
  have hsub : (E : Set Point) ⊆ T := by
    intro x hx
    let : Nonempty {n // A n} := ⟨⟨hA.choose,hA.choose_spec⟩⟩
    obtain ⟨n,hn⟩ := (lt_ciSup_iff (bdd_avg A hp hf x)).mp (he x hx)
    exact (lt_maximal_iff hA hhigh x t).mpr ⟨n,n.property,high_witness ht _ _ hn⟩
  obtain ⟨htf,hbound⟩ := h _ hhigh t ht
  have hc : (E.card : ℝ) ≤ (T.ncard : ℝ) := by
    rw [← Set.ncard_coe_finset]
    exact Nat.cast_le.mpr (Set.ncard_le_ncard hsub htf)
  exact (mul_le_mul_of_nonneg_left (hc.trans hbound) (sq_nonneg t)).trans_eq
    (by field_simp)

/-- Interchange a finite index sum with a convergent series and compare
pointwise before summation. -/
theorem sum_tsum_le {J : Type} (I : Finset J) (g : J → Point → ℝ)
    (hg : ∀ j ∈ I, Summable (g j)) (hg₀ : ∀ j ∈ I, ∀ y, 0 ≤ g j y)
    (u : Point → ℝ) (hu : Summable u) (hu₀ : ∀ y, 0 ≤ u y)
    (he : ∀ y, (∑ j ∈ I, g j y) ≤ u y) :
    (∑ j ∈ I, ∑' y, g j y) ≤ ∑' y, u y := by
  rw [← Summable.tsum_finsetSum hg]
  apply Real.tsum_le_of_sum_le (fun y ↦ sum_nonneg fun j hj ↦ hg₀ j hj y)
  exact fun E ↦ (sum_le_sum fun y _ ↦ he y).trans (hu.sum_le_tsum E fun y _ ↦ hu₀ y)

end Strong

end Odd4
