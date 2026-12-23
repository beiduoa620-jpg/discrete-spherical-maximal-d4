module

public import Odd4.Question
public import Odd4.Main

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Question

/-!
# Identification with the question stated using only mathlib

The whole-lattice sum in Question.average has finite support at every
radius. The proof also verifies nonzero denominators and boundedness of
the family whose supremum is taken.
-/

theorem squaredLength_eq (v : Lattice) : squaredLength v = Q v := (Q_eq v).symm

theorem points_eq (n : ℕ) : points n = (sphere n : Set Point) := by
  ext v
  exact (congrArg (fun z => z = (n : ℤ)) (squaredLength_eq v)).to_iff.trans mem_sphere.symm

theorem points_finite (n : ℕ) : (points n).Finite := by
  rw [points_eq]
  exact Finset.finite_toSet _

theorem r4_eq (n : ℕ) : r4 n = (sphere n).card := by
  rw [r4,points_eq,Set.ncard_coe_finset]

theorem r4_pos (n : ℕ) : 0 < r4 n := by rw [r4_eq]; exact sphere_card_pos _

theorem average_eq (n : ℕ) (f : Lattice → ℂ) (x : Lattice) :
    average n f x = avg n f x := by
  let g : Lattice → ℂ := fun v => if squaredLength v = (n : ℤ) then f (x-v) else 0
  have hz (v : Point) (h : v ∉ sphere n) : g v = 0 := by
    exact ite_eq_right (fun he => h (mem_sphere.mpr ((squaredLength_eq v).symm.trans he)))
  have he : ∑' v, g v = ∑ v ∈ sphere n, f (x-v) := by
    rw [tsum_eq_sum hz]
    exact sum_congr rfl (fun v hv => ite_eq_left ((squaredLength_eq v).trans (mem_sphere.mp hv)))
  change 1 / (r4 n : ℂ) * (∑' v, g v) = avg n f x
  rw [he,r4_eq,avg,one_div,mul_comm,div_eq_mul_inv]

theorem positive_odd_eq : (fun n : ℕ => 0 < n ∧ Odd n) = Odd := by
  funext n
  exact propext (and_iff_right_of_imp (fun h => h.pos))

theorem M_bdd {f : Lattice → ℂ} (hf : Summable (fun x => ‖f x‖ ^ 2))
    (x : Lattice) :
    BddAbove (Set.range (fun n : {n : ℕ // 0 < n ∧ Odd n} => ‖average n.val f x‖)) := by
  simp_rw [average_eq]
  exact bdd_avg_norm _ hf x

theorem M_eq (f : Lattice → ℂ) (x : Lattice) : M f x = maximal Odd f x := by
  unfold M
  simp_rw [average_eq]
  exact congrArg (fun A : ℕ → Prop => maximal A f x) positive_odd_eq

theorem endpoint_iff : Endpoint ↔ OddEndpoint := by
  unfold Endpoint OddEndpoint Weak22
  simp only [M_eq, gt_iff_lt,div_eq_mul_inv]

/-- Affirmative answer to the original question. -/
theorem answer : Endpoint := endpoint_iff.mpr oddEndpoint


end Odd4.Question

