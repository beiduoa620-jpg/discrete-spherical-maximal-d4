module

public import Odd4.Low.LocalMaximal
import Mathlib.Tactic.Positivity

/-!
# The global small-denominator estimate

At different scales the centres of a single linearisation are disjoint.
We sum the errors after squaring, using `J (2^k) = k+1`. The localised
part has a single maximal bound on the full set of centres. Finally the
quotient is chosen to preserve all samples used by the linearisation.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset Odd4.Finite

theorem sum_scale_weights (I : Finset ℕ) (B : ℝ) :
    ∑ j ∈ I, (B / ((j : ℝ) + 1)) ^ 2 ≤ (2 * B) ^ 2 := by
  let D := I.sup id + 1
  have hs : I.image (fun j => j + 1) ⊆ Icc 1 D := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact mem_Icc.mpr ⟨Nat.succ_pos _, Nat.succ_le_succ (le_sup (f := id) hj)⟩
  calc
    _ = B ^ 2 * ∑ i ∈ (I.image (fun j => j + 1) : Finset ℕ), 1 / (i : ℝ) ^ 2 := by
      rw [sum_image (fun _ _ _ _ h => Nat.add_right_cancel h), mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [Nat.cast_add, Nat.cast_one, div_pow]
      ring
    _ ≤ B ^ 2 * 2 := mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
        (sum_inv_sq_le D)) (sq_nonneg _)
    _ ≤ _ := by nlinarith [sq_nonneg B]

variable {N : ℕ} [NeZero N] {E : Finset (Vec N)}
  {k n : Vec N → ℕ} {W : Weights} {A : ℝ}

theorem global_residual (hW : WeightLaws W A)
    (hR : ∀ x ∈ E, 64 ≤ 2 ^ k x)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ (2 ^ k x) ^ 2 ≤ n x) (f : Vec N → ℂ) :
    ∑ x ∈ E, ‖finiteL W (2 ^ k x) (n x) f x - localOn W (2 ^ k x) (n x) f x‖ ^ 2 ≤
      (2 * residualCost A) ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  have hm (x) (hx : x ∈ E) : k x ∈ E.image k := mem_image_of_mem k hx
  rw [← sum_fiberwise_of_maps_to hm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_scale_weights (E.image k) (residualCost A))
    (sum_nonneg (s := univ) (fun x _ => sq_nonneg ‖f x‖)))
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  have hRj : 64 ≤ 2 ^ j := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
    exact hR x hx
  let F := E.filter (fun x => k x = j)
  have hnj (x) (hx : x ∈ F) : Admissible (n x) ∧ (2 ^ j) ^ 2 ≤ n x := by
    obtain ⟨hx', he⟩ := mem_filter.mp hx
    rw [← he]
    exact hn x hx'
  have h := finiteL_local_error hW hRj hnj f
  rw [J_dyadic, Nat.cast_add, Nat.cast_one] at h
  refine le_trans (le_of_eq (sum_congr rfl fun x hx => ?_)) h
  rw [(mem_filter.mp hx).2]

def globalCost (A : ℝ) := 2 * (2 * residualCost A + localCost A)

theorem globalCost_nonneg (hA : 0 ≤ A) : 0 ≤ globalCost A :=
  mul_nonneg (by norm_num) (add_nonneg
    (mul_nonneg (by norm_num) (residualCost_nonneg hA)) (localCost_nonneg hA))

theorem finiteL_global (hW : WeightLaws W A)
    (hR : ∀ x ∈ E, 64 ≤ 2 ^ k x)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ (2 ^ k x) ^ 2 ≤ n x) (f : Vec N → ℂ) :
    ∑ x ∈ E, ‖finiteL W (2 ^ k x) (n x) f x‖ ^ 2 ≤
      globalCost A ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  have hA := zero_le_one.trans hW.one_le
  exact energy_decompose E _
    (fun x => finiteL W (2 ^ k x) (n x) f x - localOn W (2 ^ k x) (n x) f x)
    (fun x => localOn W (2 ^ k x) (n x) f x)
    (mul_nonneg (by norm_num) (residualCost_nonneg hA)) (localCost_nonneg hA)
    (sum_nonneg fun _ _ => sq_nonneg _) (fun _ _ => (sub_add_cancel _ _).symm)
    (global_residual hW hR hn f) (localOn_maximal hW hR hn f)

theorem global_bound (hW : WeightLaws W A) : GlobalEstimate W (globalCost A) := by
  intro E k n hn f hf
  let M := E.sup (fun x => 2 ^ k x)
  obtain ⟨N, hN, hi⟩ := exists_injective_reduce (sampleSet E M)
  have : NeZero N := ⟨hN.ne'⟩
  have hE : Set.InjOn (reduce N) E := hi.mono sampleSet_center
  let k' := embed N E k
  let n' := embed N E n
  let F := embed N (sampleSet E M) f
  have hk' (y : Vec N) (hy : y ∈ E.image (reduce N)) : 64 ≤ 2 ^ k' y := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    dsimp only [k']
    rw [embed_eq hE k hx]
    exact (hn x hx).1
  have hn' (y : Vec N) (hy : y ∈ E.image (reduce N)) :
      Admissible (n' y) ∧ (2 ^ k' y) ^ 2 ≤ n' y := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    dsimp only [k', n']
    rw [embed_eq hE k hx, embed_eq hE n hx]
    exact ⟨(hn x hx).2.1, (hn x hx).2.2.1⟩
  calc
    _ = ∑ y ∈ E.image (reduce N), ‖finiteL W (2 ^ k' y) (n' y) F y‖ ^ 2 := by
      rw [sum_image hE]
      refine sum_congr rfl fun x hx => ?_
      have hM : 2 ^ k x ≤ M := le_sup (f := fun y => 2 ^ k y) hx
      dsimp only [k', n', F]
      rw [embed_eq hE k hx, embed_eq hE n hx, finiteL_embed hi W (n x) f hM hx]
    _ ≤ _ := (finiteL_global hW hk' hn' F).trans
      (mul_le_mul_of_nonneg_left (embed_energy_le hi f hf) (sq_nonneg _))

/-- The global estimate in Proposition 2.1, with one constant for all
finite choices of centres, scales and admissible squared radii. -/
theorem global_estimate (hW : WeightLaws W A) :
    ∃ K : ℝ, 0 ≤ K ∧ GlobalEstimate W K :=
  ⟨globalCost A, globalCost_nonneg (zero_le_one.trans hW.one_le), global_bound hW⟩

end Odd4.Low
