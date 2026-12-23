module

public import Odd4.Low.CubeMaximal
public import Odd4.Low.HighInput
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Lattice sums supported on multiples of an integer

The identity for `sum_reduce_zero` parametrises all offsets in the cube
whose reduction modulo `s` is zero. The elementary cardinality estimates
control both the upper and lower mass of the resulting averaging kernel.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset Odd4.Finite

def dilate (s : ℕ) : Point →+ Point where
  toFun v i := (s : ℤ) * v i
  map_zero' := by funext i; simp
  map_add' := by intro x y; funext i; simp [mul_add]

theorem dilate_apply (s : ℕ) (v : Point) (i : Fin 4) :
    dilate s v i = (s : ℤ) * v i := rfl

def stride (s N : ℕ) : Point →+ Vec N where
  toFun v := reduce N (dilate s v)
  map_zero' := by funext i; simp [reduce]
  map_add' := by intro x y; funext i; simp [reduce]

theorem stride_apply (s N : ℕ) (v : Point) :
    stride s N v = reduce N (dilate s v) := rfl

variable {s R r : ℕ} [NeZero s]

theorem dilate_injective (s : ℕ) [NeZero s] : Function.Injective (dilate s) := by
  intro u v huv
  funext i
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne s) : (s : ℤ) ≠ 0) (congrFun huv i)

theorem reduce_dilate (s : ℕ) (v : Point) : reduce s (dilate s v) = 0 := by
  funext i
  simp only [reduce, dilate_apply, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_self, zero_mul, Pi.zero_apply]

theorem mem_cube_abs {v : Point} {r : ℕ} :
    v ∈ cube r ↔ ∀ i, (v i).natAbs ≤ r := by
  rw [mem_cube]
  refine forall_congr' fun i => ?_
  rw [← abs_le, ← Int.natCast_natAbs, Int.ofNat_le]

theorem dilate_mem (s : ℕ) [NeZero s] (r : ℕ) (v : Point) :
    dilate s v ∈ cube r ↔ v ∈ cube (r / s) := by
  rw [mem_cube_abs, mem_cube_abs]
  refine forall_congr' fun i => ?_
  rw [dilate_apply, Int.natAbs_mul, Int.natAbs_natCast,
    Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (NeZero.ne s)), Nat.mul_comm]

theorem sum_reduce_zero {X : Type*} [AddCommMonoid X] (s : ℕ) [NeZero s]
    (r : ℕ) (f : Point → X) :
    ∑ v ∈ cube r with reduce s v = 0, f v =
      ∑ w ∈ cube (r / s), f (dilate s w) := by
  symm
  refine sum_bij (fun w _ => dilate s w)
    (fun w hw => mem_filter.mpr ⟨(dilate_mem s r w).mpr hw, reduce_dilate _ _⟩)
    (fun _ _ _ _ h => dilate_injective s h) ?_ (fun _ _ => rfl)
  intro v hv
  obtain ⟨hv₁, hv₂⟩ := mem_filter.mp hv
  have hd (i : Fin 4) : (s : ℤ) ∣ v i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact congrFun hv₂ i
  choose w hw using hd
  have he : dilate s w = v := funext fun i => (hw i).symm
  exact ⟨w, (dilate_mem s r w).mp (he.symm ▸ hv₁), he⟩

theorem lower_lattice_card (s R : ℕ) [NeZero s] :
    (R : ℝ) ^ 4 ≤ (s : ℝ) ^ 4 * (cube (R / s)).card := by
  rw [card_cube, Nat.cast_pow, ← mul_pow]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
  have hs : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have he : R ≤ s * (2 * (R / s) + 1) := by
    refine (Nat.lt_mul_div_succ R hs).le.trans ?_
    exact Nat.mul_le_mul_left s (by omega)
  exact_mod_cast he

theorem upper_lattice_card {s R : ℕ} (hs : s ≤ R) :
    (s : ℝ) ^ 4 * (cube (4 * R / s)).card ≤ 9 ^ 4 * (R : ℝ) ^ 4 := by
  rw [card_cube, Nat.cast_pow, ← mul_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have he : s * (2 * (4 * R / s) + 1) ≤ 9 * R := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm s 2]
    have := Nat.mul_div_le (4 * R) s
    omega
  exact_mod_cast he

theorem window_lattice_lower (s R : ℕ) [NeZero s] :
    (R : ℝ) ^ 4 ≤ (s : ℝ) ^ 4 * ∑ w ∈ cube (4 * R / s), window R (dilate s w) := by
  have hs : cube (R / s) ⊆ cube (4 * R / s) := by
    intro w hw
    rw [mem_cube_abs] at hw ⊢
    exact fun i => (hw i).trans (Nat.div_le_div_right (by omega))
  have he (w : Point) (hw : w ∈ cube (R / s)) : window R (dilate s w) = 1 := by
    apply window_one
    rw [dilate_mem, mem_cube_abs]
    exact fun i => (mem_cube_abs.mp hw i).trans (Nat.div_le_div_right (by omega))
  refine (lower_lattice_card s R).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun w _ _ => (window_bounds R _).1))
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul, mul_one]

end Odd4.Low
