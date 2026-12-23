module

public import Odd4.Weighted.Below.Blocks
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Tactic.FieldSimp

/-!
# The odd maximal function of a point mass is not square summable

Each block of odd squared radii supplies at least `N²` centers at height
at least `1/(768N)`. Blocks can be taken outside any prescribed finite
set. On the other hand `Odd4.trim_delta` vanishes at every center.
-/

@[expose] public section

namespace Odd4

open Finset Weighted.Below

theorem odd_delta_block {N : ℕ} {x : Point} (hx : x ∈ block 0 N) :
    1 / (768 * (N : ℝ)) ≤ maximal (fun n : ℕ => Odd n) delta x := by
  obtain ⟨a,ha,_,_,hxa,hcard⟩ := block_witness hx
  rw [pow_zero,one_mul] at hxa hcard
  calc
    _ ≤ 1 / ((sphere a).card : ℝ) :=
      one_div_le_one_div_of_le (card_sphere_pos _) (by exact_mod_cast hcard)
    _ = ‖avg a delta x‖ := (norm_avg_delta hxa).symm
    _ ≤ _ := le_ciSup (bdd_avg_norm (fun n : ℕ => Odd n) delta_summable_sq x) ⟨a,ha⟩

private lemma odd_delta_energy {N : ℕ} (hN : 0 < N) :
    (1/768 : ℝ)^2 ≤ ∑ x ∈ block 0 N, (maximal (fun n : ℕ => Odd n) delta x)^2 := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  calc
    _ = (N : ℝ)^2 * (1 / (768 * (N : ℝ)))^2 := by field_simp
    _ ≤ ((block 0 N).card : ℝ) * (1 / (768 * (N : ℝ)))^2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast block_card 0 hN) (sq_nonneg _)
    _ = ∑ _ ∈ block 0 N, (1 / (768 * (N : ℝ)))^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun _ hx => pow_le_pow_left₀ (by positivity) (odd_delta_block hx) _

/-- Failure of strong type at the endpoint already for odd squared radii. -/
theorem odd_delta_not_summable :
    ¬ Summable (fun x => (maximal (fun n : ℕ => Odd n) delta x)^2) := by
  intro h
  obtain ⟨S,hS⟩ := summable_iff_vanishing_norm.mp h ((1/768 : ℝ)^2) (by norm_num)
  let N := (S.sup fun y => (Q y).natAbs) + 1
  have hN : 0 < N := Nat.succ_pos _
  have hdis : Disjoint (block 0 N) S := by
    apply disjoint_left.mpr
    intro x hx hxs
    obtain ⟨a,_,ha,_,hxa,_⟩ := block_witness hx
    have hq := mem_sphere.mp hxa
    rw [pow_zero,one_mul] at hq
    have hlt : (Q x).natAbs < N := Nat.lt_succ_of_le (le_sup (f := fun y => (Q y).natAbs) hxs)
    rw [hq,Int.natAbs_natCast] at hlt
    omega
  have hsmall := hS (block 0 N) hdis
  rw [Real.norm_eq_abs,abs_of_nonneg (sum_nonneg (fun _ _ => sq_nonneg _))] at hsmall
  exact hsmall.not_ge (odd_delta_energy hN)

end Odd4
