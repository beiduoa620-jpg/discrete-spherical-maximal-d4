module

public import Odd4.Large.Transfer
public import Odd4.Delta
public import Odd4.Sieve.Estimate

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Large

/-!
# Local sums with a variable set of denominators

Weighted Cauchy–Schwarz charges the row and column projections separately.
The set of active denominators may depend on the centre.
-/

open Odd4.Low Odd4.Recovery Odd4.Sieve

variable {R q : ℕ} {W : Weights} {A K B M : ℝ} {n : Point → ℕ}
  {E : Finset Point} {f : Point → ℂ} {S : Finset ℕ}

theorem sum_rows (E : Finset Point) (S : Finset ℕ) (hs : ∀ q ∈ S, 0 < q)
    (I : Point → Finset ℕ) (g : ℕ → Point → ℂ)
    (hi : ∀ x ∈ E, I x ⊆ S) (hb : 0 ≤ B)
    (hr : ∀ x ∈ E, mass (I x) ≤ B)
    (hc : ∀ q ∈ S, ∑ x ∈ E with q ∈ I x, ‖g q x‖ ^ 2 ≤ (1 / (q : ℝ)) ^ 2 * K) :
    ∑ x ∈ E, ‖∑ q ∈ I x, g q x‖ ^ 2 ≤ B * (mass S * K) := by
  have point (x : Point) (hx : x ∈ E) :
      ‖∑ q ∈ I x, g q x‖ ^ 2 ≤ B * ∑ q ∈ S with q ∈ I x, (q : ℝ) * ‖g q x‖ ^ 2 := by
    have he : S.filter (fun q => q ∈ I x) = I x := by
      ext q
      rw [mem_filter, and_iff_right_of_imp (fun h => hi x hx h)]
    rw [he]
    refine le_trans (weighted_point _ (fun q : ℕ => 1 / (q : ℝ))
      (fun q => g q x) (fun q => (q : ℝ) * ‖g q x‖ ^ 2) (fun _ _ => by positivity)
      ?_ (fun _ _ => by positivity)) ?_
    · intro q hq
      have hpos := hs _ (hi x hx hq)
      field_simp
      exact le_rfl
    · exact mul_le_mul_of_nonneg_right (hr x hx) (sum_nonneg (fun _ _ => by positivity))
  refine (sum_le_sum point).trans ?_
  simp_rw [sum_filter]
  rw [← mul_sum, sum_comm]
  apply mul_le_mul_of_nonneg_left _ hb
  rw [mass, sum_mul]
  apply sum_le_sum
  intro q hq
  have hpos := hs _ hq
  simp_rw [← mul_ite_zero]
  rw [← mul_sum, ← sum_filter]
  refine (mul_le_mul_of_nonneg_left (hc q hq) (by positivity : (0 : ℝ) ≤ q)).trans_eq ?_
  field_simp

theorem local_D (hW : WeightLaws W A) (hR : 64 ≤ R)
    (hq : 1 ≤ q) (hq' : q ≤ 2 * R)
    (hE : ∀ x ∈ E, InBox R x)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ R ^ 2 ≤ n x ∧ n x ≤ 4 * R ^ 2)
    (hf : (∑ y ∈ pad R, ‖f y‖ ^ 2) ≤ M ^ 2) :
    ∑ x ∈ E, ‖D W R q (n x) f x‖ ^ 2 ≤
      (1 / (q : ℝ)) ^ 2 * ((denominatorCost A) ^ 2 * M ^ 2) := by
  let g : Point → ℂ := fun y => if y ∈ pad R then f y else 0
  have hg (y : Point) (hy : y ∉ pad R) : ‖g y‖ ^ 2 = 0 := by simp only [g,ite_eq_right hy,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  have he (x : Point) (hx : x ∈ E) : D W R q (n x) f x = D W R q (n x) g x := by
    rw [D_local hW hR hq hq' (hE x hx) (hn x hx).2.2,
      D_local hW hR hq hq' (hE x hx) (hn x hx).2.2]
    congr 1
    exact sum_congr rfl (fun y hy => by simp only [g,ite_eq_left hy])
  have ht : ∑' y, ‖g y‖ ^ 2 ≤ M ^ 2 := by
    rw [tsum_eq_sum hg]
    refine le_trans (le_of_eq ?_) hf
    exact sum_congr rfl (fun y hy => by simp only [g,ite_eq_left hy])
  rw [sum_congr rfl (fun x hx => congrArg (fun z : ℂ => ‖z‖^2) (he x hx))]
  refine (D_energy_bound hW hR hq hq' E n
    (fun x hx => ⟨(hn x hx).1,(hn x hx).2.1⟩) g (summable_of_ne_finset_zero hg)).trans ?_
  refine (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans_eq ?_
  ring


theorem local_sum (hW : WeightLaws W A) (hR : 64 ≤ R)
    (hs : S ⊆ Icc 1 (2 * R)) (hE : ∀ x ∈ E, InBox R x)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ R ^ 2 ≤ n x ∧ n x ≤ 4 * R ^ 2)
    (hf : (∑ y ∈ pad R, ‖f y‖ ^ 2) ≤ M ^ 2) :
    ∑ x ∈ E, ‖∑ q ∈ S, D W R q (n x) f x‖ ^ 2 ≤
      mass S ^ 2 * ((denominatorCost A) ^ 2 * M ^ 2) := by
  exact sum_weighted E S (fun q => 1 / q) (fun q x => D W R q (n x) f x) _
    (fun _ _ => by positivity) (fun _ hq => local_D hW hR
      (mem_Icc.mp (hs hq)).1 (mem_Icc.mp (hs hq)).2 hE hn hf)

theorem local_avg (hW : WeightLaws Delta.weights A) (hR : 64 ≤ R)
    (hE : ∀ x ∈ E, InBox R x)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ R ^ 2 ≤ n x ∧ n x ≤ 4 * R ^ 2)
    (hf : (∑ y ∈ pad R, ‖f y‖ ^ 2) ≤ M ^ 2) :
    ∑ x ∈ E, ‖avg (n x) f x‖ ^ 2 ≤
      (3 * (J R : ℝ)) ^ 2 * (denominatorCost A ^ 2 * M ^ 2) := by
  have he (x : Point) (hx : x ∈ E) := (Delta.sum_D hR (hn x hx).2.2 f x).symm
  rw [sum_congr rfl (fun x hx => congrArg (fun z : ℂ => ‖z‖^2) (he x hx))]
  exact (local_sum hW hR Subset.rfl hE hn hf).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mass_nonneg _)
      (mass_total (by omega : 0 < R)) _) (by positivity))


end Odd4.Large
