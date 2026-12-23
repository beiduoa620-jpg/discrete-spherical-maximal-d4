module

public import Odd4.Weighted.Below.Blocks

/-!
# Weak lower estimates for valuation weights

For the weak sequence norm, one center on each sphere of squared radius
`2^j` suffices. At the endpoint a common positive threshold is chosen
below all the positive weights in the finite test. The odd parts of
the radii then vary with the weight, yielding a block of cardinality
comparable to the square of the weight divided by the threshold.
-/

@[expose] public section

namespace Odd4.Weighted

open Finset Below

theorem weakLower (p : ℝ) (hp : 0 < p) : WeakLower p := by
  refine ⟨(24 : ℝ)^p,by positivity,?_⟩
  intro w hw D _ h t ht J hj
  choose point hpoint using fun j : ℕ => sphere_nonempty (2^j)
  have hinj : Function.Injective point := by
    intro j k h
    have hx := hpoint j
    rw [h] at hx
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) (sphere_unique hx (hpoint k))
  have htest : (t/24)^p * ((J.image point).card : ℝ) ≤ D := by
    apply weak_delta_test hp h (by positivity)
    intro x hx
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hx
    refine ⟨j,1,odd_one,?_⟩
    rw [mul_one]
    calc
      t/24 < w j/24 := div_lt_div_of_pos_right (hj _ hj') (by norm_num)
      _ = w j * (1/24) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (norm_avg_delta_pow (hpoint _)) (hw _)
  rw [card_image_of_injective _ hinj,Real.div_rpow ht.le (by norm_num),div_mul_eq_mul_div] at htest
  rw [mul_comm ((24 : ℝ)^p) D]
  exact (div_le_iff₀ (by positivity : 0 < (24 : ℝ)^p)).mp htest

private lemma choose_scale {t u : ℝ} (ht : 0 < t) (hu : 1536*t ≤ u) :
    ∃ N : ℕ, 0 < N ∧ 1536*t*N ≤ u ∧ u ≤ 3072*t*N := by
  have hp : 0 < 1536*t := by positivity
  have h₁ : 1 ≤ u/(1536*t) := (one_le_div hp).mpr hu
  let N := ⌊u/(1536*t)⌋₊
  have hN : 0 < N := Nat.floor_pos.mpr h₁
  have hn₁ : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N from hN)
  refine ⟨N,hN,?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hp).mp (Nat.floor_le (zero_le_one.trans h₁))
  · have hle : u/(1536*t) ≤ 2*N := (Nat.lt_floor_add_one _).le.trans
      (by change (N : ℝ) + 1 ≤ 2*N; linarith)
    exact ((div_le_iff₀ hp).mp hle).trans (by ring_nf; exact le_rfl)

private lemma weighted_block {j N : ℕ} {t u : ℝ} (ht : 0 < t) (hn : 0 < N)
    (hu : 1536*t*N ≤ u) {x : Point} (hx : x ∈ block j N) :
    ∃ a : ℕ, Odd a ∧ t < u * ‖avg (2^j*a) delta x‖ := by
  obtain ⟨a,ha,_,_,hxa,hcard⟩ := block_witness hx
  refine ⟨a,ha,?_⟩
  rw [norm_avg_delta hxa,← mul_div_assoc,mul_one,lt_div_iff₀ (card_sphere_pos _)]
  calc
    _ ≤ t * (768 * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) ht.le
    _ < 1536 * t * (N : ℝ) := by nlinarith [mul_pos ht (show 0 < (N : ℝ) by exact_mod_cast hn)]
    _ ≤ _ := hu

/-- Weak type `(2,2)` forces the full square sum of the weights.
The proof applies separately to each finite test, so a positive
minimum of the whole sequence is never required. -/
theorem weakLowerTwo : WeakLowerTwo := by
  refine ⟨(3072 : ℝ)^2, by positivity, ?_⟩
  intro w hw D hD h I
  let J := I.filter fun j => 0 < w j
  have hsum : (∑ j ∈ J, w j ^ (2 : ℝ)) = ∑ j ∈ I, w j ^ (2 : ℝ) := by
    apply sum_filter_of_ne
    intro j _ hne
    exact lt_of_le_of_ne (hw _) (fun he => hne (by rw [← he]; norm_num))
  rw [← hsum]
  by_cases hJ : J.Nonempty
  · obtain ⟨j₀,hj₀,hmin⟩ := exists_min_image J w hJ
    let t := w j₀ / 1536
    have ht : 0 < t := div_pos (mem_filter.mp hj₀).2 (by norm_num)
    have hsmall (j : ℕ) (hj : j ∈ J) : 1536*t ≤ w j := by
      unfold t
      linarith only [hmin j hj]
    choose! N hn hlo hhi using fun j hj => choose_scale ht (hsmall j hj)
    let E := J.biUnion (fun j => block j (N j))
    have htst : t^(2 : ℝ) * (E.card : ℝ) ≤ D := by
      apply weak_delta_test (by norm_num) h ht
      intro x hx
      obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hx
      obtain ⟨a,ha,htx⟩ := weighted_block ht (hn _ hj) (hlo _ hj) hxj
      exact ⟨j,a,ha,htx⟩
    have hdis : Set.PairwiseDisjoint (↑J : Set ℕ) (fun j => block j (N j)) :=
      fun _ _ _ _ hjk => block_disjoint hjk _ _
    have hcard : (∑ j ∈ J, (N j : ℝ)^2) ≤ (E.card : ℝ) := by
      have h' : (∑ j ∈ J, (N j)^2) ≤ E.card := by
        unfold E
        rw [card_biUnion hdis]
        exact sum_le_sum (fun j hj => block_card j (hn j hj))
      exact_mod_cast h'
    rw [Real.rpow_two] at htst
    simp only [Real.rpow_two]
    calc
      _ ≤ ∑ j ∈ J, (3072*t*N j)^2 :=
        sum_le_sum fun j hj => pow_le_pow_left₀ (hw j) (hhi j hj) _
      _ = 3072^2 * (t^2 * ∑ j ∈ J, (N j : ℝ)^2) := by
        rw [Finset.mul_sum,Finset.mul_sum]
        exact sum_congr rfl (fun _ _ => by ring)
      _ ≤ 3072^2 * (t^2 * E.card) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcard (sq_nonneg _)) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left htst (by norm_num)
  · rw [not_nonempty_iff_eq_empty.mp hJ,sum_empty]
    positivity

end Odd4.Weighted
