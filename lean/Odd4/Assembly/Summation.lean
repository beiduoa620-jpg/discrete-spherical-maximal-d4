module

public import Odd4.Assembly.Scales
public import Odd4.Low.HighInput

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Assembly

/-!
# The finite inequality from the global low-denominator estimate

The centres have already chosen their radii. Hence the full-input
low-denominator term is counted exactly once at each centre, and its
global bound can be used after the sum over all boxes and all scales.
-/

open Filter Odd4.Low Odd4.Sieve

variable {A K P : ℝ} {N : ℕ} {E : Finset Point} {n : Point → ℕ} {F : Point → ℝ}

theorem sum_tiled (hW : WeightLaws Delta.weights A)
    (hk : HighInputEstimate Delta.weights K)
    (hready : ∀ R, N ≤ R → ∃ B, Ready A R B)
    (hn : ∀ x ∈ E, Admissible (n x)) (hlarge : ∀ x ∈ E, N ≤ 2 ^ index (n x))
    (hF : ∀ y, 0 ≤ F y) (hf : Summable fun y => F y ^ 2) :
    ∑ x ∈ E, trim (n x) F x ^ 2 ≤
      4 * (∑ x ∈ E, base (2 ^ index (n x)) n F x ^ 2) +
      boxCost A K * (totalRate * (7 ^ 4 * energy F)) := by
  let k := fun x => index (n x)
  let S := E.image k
  let X := fun i => E.filter (fun x => k x = i)
  have hm : ∀ x ∈ E, k x ∈ S := fun _ hx => mem_image_of_mem _ hx
  have hi (i : ℕ) (hi : i ∈ S) :
      ∑ x ∈ X i, trim (n x) F x ^ 2 ≤
        4 * (∑ x ∈ X i, base (2 ^ k x) n F x ^ 2) +
        boxCost A K * (rate (2 ^ i) ^ 2 * (7 ^ 4 * energy F)) := by
    obtain ⟨x,hx,hxi⟩ := mem_image.mp hi
    have hN : N ≤ 2 ^ i := by rw [← hxi]; exact hlarge x hx
    obtain ⟨B,hB⟩ := hready _ hN
    have hni : ∀ y ∈ X i, Admissible (n y) ∧
        (2 ^ i) ^ 2 ≤ n y ∧ n y < 4 * (2 ^ i) ^ 2 := by
      intro y hy
      obtain ⟨hy',hi'⟩ := mem_filter.mp hy
      rw [← hi']
      exact ⟨hn y hy',dyadic (hn y hy')⟩
    refine (tiled hW hk hB hni hF hf).trans_eq ?_
    have he : (∑ y ∈ X i, base (2 ^ i) n F y ^ 2) =
        ∑ y ∈ X i, base (2 ^ k y) n F y ^ 2 :=
      sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]
    rw [he]
  rw [← sum_fiberwise_of_maps_to hm]
  refine (sum_le_sum hi).trans ?_
  unfold X
  rw [sum_add_distrib,← mul_sum,sum_fiberwise_of_maps_to hm,← mul_sum,← sum_mul]
  have hrate : ∑ i ∈ S, rate (2 ^ i) ^ 2 ≤ totalRate :=
    rate_summable.sum_le_tsum S (fun _ _ => sq_nonneg _)
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hrate (mul_nonneg (by norm_num) (energy_nonneg F)))
    (boxCost_nonneg _ _)) _

theorem sum_large (hW : WeightLaws Delta.weights A)
    (hk : HighInputEstimate Delta.weights K) (hg : GlobalEstimate Delta.weights P)
    (hready : ∀ R, N ≤ R → ∃ B, Ready A R B)
    (hn : ∀ x ∈ E, Admissible (n x)) (hlarge : ∀ x ∈ E, N ≤ 2 ^ index (n x))
    (hF : ∀ y, 0 ≤ F y) (hf : Summable fun y => F y ^ 2) :
    ∑ x ∈ E, trim (n x) F x ^ 2 ≤
      (4 * P ^ 2 + boxCost A K * totalRate * 7 ^ 4) * energy F := by
  have hchoice (x : Point) (hx : x ∈ E) :
      64 ≤ 2 ^ index (n x) ∧ Admissible (n x) ∧
      (2 ^ index (n x)) ^ 2 ≤ n x ∧ n x < 4 * (2 ^ index (n x)) ^ 2 := by
    obtain ⟨_,h⟩ := hready _ (hlarge x hx)
    exact ⟨h.reg.big,hn x hx,dyadic (hn x hx)⟩
  have hC : Summable fun y => ‖toC F y‖ ^ 2 := by simpa only [norm_toC,sq_abs] using hf
  have hb := hg E (fun x => index (n x)) n hchoice (toC F) hC
  have he : ∑' y, ‖toC F y‖ ^ 2 = energy F := by simp only [norm_toC,sq_abs,energy]
  rw [he] at hb
  refine (sum_tiled hW hk hready hn hlarge hF hf).trans ?_
  rw [add_mul,mul_assoc 4]
  exact add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num))
    (le_of_eq (by ring))

theorem finite_of_global {P : ℝ} (hg : GlobalEstimate Delta.weights P) :
    ∃ C : ℝ, 0 ≤ C ∧ LinearizedTrim C := by
  obtain ⟨A,hW⟩ := Delta.weight_laws
  obtain ⟨K,_,hk⟩ := high_input_estimate hW
  obtain ⟨N,hready⟩ := eventually_atTop.1 (eventually_ready hW)
  let D := 4 * P ^ 2 + boxCost A K * totalRate * 7 ^ 4
  have hd : 0 ≤ D := by
    have := boxCost_nonneg A K
    have := totalRate_nonneg
    unfold D
    positivity
  refine ⟨(↑(4*N^2 : ℕ) : ℝ) + D,by positivity,?_⟩
  intro F hF hf E n hn
  let S := E.filter (fun x => N ≤ 2 ^ index (n x))
  let U := E.filter (fun x => ¬ N ≤ 2 ^ index (n x))
  have hsmall (x : Point) (hx : x ∈ U) : n x < 4 * N ^ 2 := by
    obtain ⟨he,hlt⟩ := mem_filter.mp hx
    exact (dyadic (hn x he)).2.trans_le
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (lt_of_not_ge hlt).le 2))
  have hlarge := sum_large hW hk hg hready
    (E := S) (n := n) (fun x hx => hn x (mem_filter.mp hx).1)
    (fun _ hx => (mem_filter.mp hx).2) hF hf
  rw [← sum_filter_add_sum_filter_not E (fun x => N ≤ 2 ^ index (n x)),add_mul,add_comm]
  exact add_le_add (bounded_radii hsmall hF hf) hlarge


end Odd4.Assembly

