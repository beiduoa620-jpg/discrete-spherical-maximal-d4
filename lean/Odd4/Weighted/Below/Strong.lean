module

public import Odd4.Weighted.Below.Interval

/-!
# Lower strong bounds, including the one-deletion operator

Use a single segment for the entire finite set of valuation indices.
There are `L` distinct centers for every index, while the support of the
input has at most `4L` points. The segment-value lemma applies to both
operators.
-/

@[expose] public section

namespace Odd4.Weighted

open Finset Below Function

theorem strongLower (b : Bool) (p : ℝ) (hp : 0 < p) : StrongLower b p := by
  refine ⟨4 * (24 : ℝ)^p,by positivity,?_⟩
  intro w hw D hD h I
  let L := (I.sup fun j => (hit j).a.natAbs) + 1
  have hL : 0 < L := Nat.succ_pos _
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hsize (j : ℕ) (hj : j ∈ I) : (hit j).a ≤ L := by
    have hle : (hit j).a.natAbs < L :=
      Nat.lt_succ_of_le (le_sup (f := fun i => (hit i).a.natAbs) hj)
    omega
  let f := indicator (segment L)
  let J := I ×ˢ range L
  let index (x : Point) := (invFun center x).1
  have hind (q : ℕ × ℕ) : index (center q) = q.1 := by
    unfold index
    rw [leftInverse_invFun center_injective q]
  have htest := h f (indicator_summable _ hp) (J.image center) index (fun _ => 1)
    (fun _ _ => odd_one)
  rw [sum_image center_injective.injOn] at htest
  simp only [hind,mul_one] at htest
  have hf : (∑' y, ‖f y‖^p) ≤ 4 * (L : ℝ) := by
    unfold f
    rw [indicator_tsum _ hp]
    exact_mod_cast segment_card hL
  have hpoint (q : ℕ × ℕ) (hq : q ∈ J) :
      w q.1 ^ p ≤ (24 : ℝ)^p * (w q.1 * value b (2^q.1) f (center q))^p := by
    obtain ⟨hj,ht⟩ := mem_product.mp hq
    have hv : (1 : ℝ)/24 ≤ value b (2^q.1) f (center q) :=
      segment_value (hsize _ hj) (mem_range.mp ht) b
    have hmul := mul_le_mul_of_nonneg_left hv (hw q.1)
    rw [← Real.mul_rpow (by norm_num) (mul_nonneg (hw _) (value_nonneg _ _ _ _))]
    exact Real.rpow_le_rpow (hw _) (by linarith only [hmul]) hp.le
  apply le_of_mul_le_mul_left _ hL'
  calc
    (L : ℝ) * (∑ j ∈ I, w j ^ p) = ∑ q ∈ J, w q.1 ^ p := by
      unfold J
      rw [sum_product,Finset.mul_sum]
      exact sum_congr rfl (fun _ _ => by simp)
    _ ≤ ∑ q ∈ J, (24 : ℝ)^p * (w q.1 * value b (2^q.1) f (center q))^p :=
      sum_le_sum hpoint
    _ = (24 : ℝ)^p * (∑ q ∈ J, (w q.1 * value b (2^q.1) f (center q))^p) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (24 : ℝ)^p * (D * (4 * (L : ℝ))) :=
      mul_le_mul_of_nonneg_left (htest.trans (mul_le_mul_of_nonneg_left hf hD)) (by positivity)
    _ = (L : ℝ) * (4 * (24 : ℝ)^p * D) := by ring

end Odd4.Weighted
