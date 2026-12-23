module

public import Odd4.Low.Pointwise
public import Odd4.Low.Statement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The small-denominator operator on a high input

The short part maps the first moment of the input into the second moment
of the output. We take the quotient large enough to separate the support
of its kernel. The rest is controlled by the square-summable error estimate.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset Odd4.Finite

variable {N R : ℕ} [NeZero N] {W : Weights} {A : ℝ}

private theorem box_sum_sq (hinj : Set.InjOn (reduce N) (cube (4 * R))) (f : Vec N → ℂ) :
    ∑ x, (∑ v ∈ cube (4 * R), ‖f (x - reduce N v)‖) ^ 2 ≤
      ((cube (4 * R)).card : ℝ) * (∑ x, ‖f x‖) ^ 2 := by
  let F (x : Vec N) := ∑ v ∈ cube (4 * R), ‖f (x - reduce N v)‖
  have h₁ (x : Vec N) : F x ≤ ∑ y, ‖f y‖ := by
    let g (v : Point) := x - reduce N v
    have hg : Set.InjOn g (cube (4 * R)) :=
      fun _ hv _ hw h => hinj hv hw (sub_right_injective h)
    have hu := sum_le_univ_sum_of_nonneg (s := (cube (4 * R)).image g)
      (f := fun y => ‖f y‖) (fun _ => norm_nonneg _)
    rw [sum_image hg] at hu
    exact hu
  have h₂ : ∑ x, F x = ((cube (4 * R)).card : ℝ) * ∑ y, ‖f y‖ := by
    dsimp only [F]
    rw [sum_comm]
    have he (v : Point) : ∑ x, ‖f (x - reduce N v)‖ = ∑ x, ‖f x‖ :=
      Equiv.sum_comp (Equiv.subRight (reduce N v)) (fun x => ‖f x‖)
    simp only [he, sum_const, nsmul_eq_mul]
  calc
    _ ≤ ∑ x, F x * ∑ y, ‖f y‖ := by
      refine sum_le_sum fun x _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left (h₁ x) (sum_nonneg fun _ _ => norm_nonneg _)
    _ = _ := by rw [← sum_mul, h₂, mul_assoc, sq]

theorem windowMajorant_energy (hR : 0 < R)
    (hinj : Set.InjOn (reduce N) (cube (4 * R))) (f : Vec N → ℂ) :
    ∑ x, windowMajorant R f x ^ 2 ≤ (81 / (R : ℝ) ^ 2) ^ 2 * (∑ x, ‖f x‖) ^ 2 := by
  have hsize : ((cube (4 * R)).card : ℝ) ≤ (9 * (R : ℝ)) ^ 4 := by
    rw [card_cube]
    exact_mod_cast Nat.pow_le_pow_left (by omega : 2 * (4 * R) + 1 ≤ 9 * R) 4
  simp only [windowMajorant, div_pow, ← sum_div]
  refine (div_le_div_of_nonneg_right ((box_sum_sq hinj f).trans
    (mul_le_mul_of_nonneg_right hsize (sq_nonneg _))) (by positivity)).trans_eq ?_
  field_simp
  ring

theorem short_power_bound (hR : 0 < R) :
    shortLimit R ^ 5 * (R : ℝ) ^ (7 / 4 : ℝ) / (R : ℝ) ^ 2 ≤ logCost / J R := by
  have hr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hr' := zero_lt_one.trans_le hr
  have hj : 0 < (J R : ℝ) := by exact_mod_cast J_pos R
  have hL := logCost_pos
  have hP := shortLimit_pos hR
  rw [div_le_div_iff₀ (by positivity) hj, mul_comm _ (J R : ℝ)]
  refine (mul_le_mul_of_nonneg_right (J_short hR) (by positivity)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hL.le
  rw [root8_short, shortLimit_pow, ← Real.rpow_add hr', ← Real.rpow_add hr',
    ← Real.rpow_natCast (R : ℝ) 2]
  exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num)

theorem shortOn_high (hW : WeightLaws W A) (hR : 64 ≤ R)
    (hinj : Set.InjOn (reduce N) (cube (4 * R)))
    (E : Finset (Vec N)) (n : Vec N → ℕ)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ R ^ 2 ≤ n x)
    (f : Vec N → ℂ) {M : ℝ} (_hM : 0 ≤ M)
    (hf : ∑ x, ‖f x‖ ≤ (R : ℝ) ^ (7 / 4 : ℝ) * M) :
    ∑ x ∈ E, ‖shortOn W R (n x) f x‖ ^ 2 ≤
      (3888 * A * logCost / J R) ^ 2 * M ^ 2 := by
  have hA := zero_lt_one.trans_le hW.one_le
  have hr : 0 < R := by omega
  have hP := shortLimit_pos hr
  calc
    _ ≤ ∑ x ∈ E, (48 * A * shortLimit R ^ 5 * windowMajorant R f x) ^ 2 :=
      sum_le_sum fun x hx => pow_le_pow_left₀ (norm_nonneg _)
        (shortOn_pointwise hW hR (hn x hx).1 (hn x hx).2 f x) 2
    _ ≤ (48 * A * shortLimit R ^ 5) ^ 2 *
        ((81 / (R : ℝ) ^ 2) ^ 2 * ((R : ℝ) ^ (7 / 4 : ℝ) * M) ^ 2) := by
      simp only [mul_pow _ (windowMajorant R f _), ← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact (sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)).trans
        ((windowMajorant_energy hr hinj f).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sum_nonneg (fun _ _ => norm_nonneg _)) hf 2) (sq_nonneg _)))
    _ = (3888 * A * (shortLimit R ^ 5 * (R : ℝ) ^ (7 / 4 : ℝ) / (R : ℝ) ^ 2)) ^ 2 *
          M ^ 2 := by ring
    _ ≤ _ := by
      rw [mul_div_assoc (3888 * A) logCost]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (short_power_bound hr) (by positivity : 0 ≤ 3888 * A)) 2) (sq_nonneg _)

def highCost (A : ℝ) := 2 * (shortErrorCost A + 3888 * A * logCost)

theorem highCost_nonneg (hA : 0 ≤ A) : 0 ≤ highCost A :=
  mul_nonneg (by norm_num) (add_nonneg (shortErrorCost_nonneg hA)
    (mul_nonneg (mul_nonneg (by norm_num) hA) logCost_pos.le))

theorem finiteL_high (hW : WeightLaws W A) (hR : 64 ≤ R)
    (hinj : Set.InjOn (reduce N) (cube (4 * R)))
    (E : Finset (Vec N)) (n : Vec N → ℕ)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ R ^ 2 ≤ n x)
    (f : Vec N → ℂ) {M : ℝ} (hM : 0 ≤ M) (hf₂ : ∑ x, ‖f x‖ ^ 2 ≤ M ^ 2)
    (hf₁ : ∑ x, ‖f x‖ ≤ (R : ℝ) ^ (7 / 4 : ℝ) * M) :
    ∑ x ∈ E, ‖finiteL W R (n x) f x‖ ^ 2 ≤ (highCost A / J R) ^ 2 * M ^ 2 := by
  have hA := zero_le_one.trans hW.one_le
  have hL := logCost_pos
  rw [highCost, mul_div_assoc, add_div]
  refine energy_decompose E _
    (fun x => finiteL W R (n x) f x - shortOn W R (n x) f x)
    (fun x => shortOn W R (n x) f x)
    (div_nonneg (shortErrorCost_nonneg hA) (Nat.cast_nonneg _))
    (by positivity) (sq_nonneg _) (fun _ _ => (sub_add_cancel _ _).symm) ?_
    (shortOn_high hW hR hinj E n hn f hM hf₁)
  exact (finiteL_short_error hW hR E n hn f).trans (mul_le_mul_of_nonneg_left hf₂ (sq_nonneg _))

theorem finiteL_embed {E : Finset Point} {M : ℕ}
    (hinj : Set.InjOn (reduce N) (sampleSet E M))
    (W : Weights) (n : ℕ) (f : Point → ℂ) (hR : R ≤ M) {x : Point} (hx : x ∈ E) :
    finiteL W R n (embed N (sampleSet E M) f) (reduce N x) = L W R n f x :=
  sum_congr rfl fun q _ => finiteD_embed hinj W q n f hR hx

theorem high_input_bound (hW : WeightLaws W A) : HighInputEstimate W (highCost A) := by
  intro R hR E n hn f M hM hs₂ hs₁ hf₂ hf₁
  obtain ⟨N, hN, hi⟩ := exists_injective_reduce (sampleSet E R ∪ cube (4 * R))
  have : NeZero N := ⟨hN.ne'⟩
  have hinj : Set.InjOn (reduce N) (sampleSet E R) := hi.mono subset_union_left
  have hbox : Set.InjOn (reduce N) (cube (4 * R)) := hi.mono subset_union_right
  have hE : Set.InjOn (reduce N) E := hinj.mono sampleSet_center
  let n' := embed N E n
  let F := embed N (sampleSet E R) f
  have hn' (y : Vec N) (hy : y ∈ E.image (reduce N)) :
      Admissible (n' y) ∧ R ^ 2 ≤ n' y := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    dsimp only [n']
    rw [embed_eq hE n hx]
    exact ⟨(hn x hx).1, (hn x hx).2.1⟩
  calc
    _ = ∑ y ∈ E.image (reduce N), ‖finiteL W R (n' y) F y‖ ^ 2 := by
      rw [sum_image hE]
      refine sum_congr rfl fun x hx => ?_
      dsimp only [n', F]
      rw [embed_eq hE n hx, finiteL_embed hinj W (n x) f le_rfl hx]
    _ ≤ _ := finiteL_high hW hR hbox _ n' hn' F hM
      ((embed_energy_le hinj f hs₂).trans hf₂) ((embed_norm_le hinj f hs₁).trans hf₁)

/-- The high-input estimate of Proposition 2.1 for arbitrary finite centre sets. -/
theorem high_input_estimate (hW : WeightLaws W A) :
    ∃ K : ℝ, 0 ≤ K ∧ HighInputEstimate W K :=
  ⟨highCost A, highCost_nonneg (zero_le_one.trans hW.one_le), high_input_bound hW⟩

end Odd4.Low
