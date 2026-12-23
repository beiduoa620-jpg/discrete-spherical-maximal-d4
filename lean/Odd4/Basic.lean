module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.NumberTheory.SumFourSquares
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases

/-!
# Lattice spheres in dimension four

The parameter `n` is the squared radius. The bounding interval in the definition of
`sphere` is used only to construct a finite set. The theorem `mem_sphere` removes it.
-/

@[expose] public section

namespace Odd4

abbrev Point := Fin 4 → ℤ

def Q (v : Point) : ℤ := ∑ i, v i ^ 2

theorem Q_eq (v : Point) : Q v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  simp [Q, Fin.sum_univ_succ]
  ring

theorem Q_nonneg (v : Point) : 0 ≤ Q v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem sq_le_Q (v : Point) (i : Fin 4) : v i ^ 2 ≤ Q v :=
  Finset.single_le_sum (f := fun j => v j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem Q_neg (v : Point) : Q (-v) = Q v := by simp [Q]

theorem Q_sub_comm (x y : Point) : Q (x - y) = Q (y - x) := by
  rw [← Q_neg (x - y), neg_sub]

def cube (r : ℕ) : Finset Point :=
  Fintype.piFinset (fun _ => Finset.Icc (-(r : ℤ)) (r : ℤ))

@[simp] theorem mem_cube {v : Point} {r : ℕ} :
    v ∈ cube r ↔ ∀ i, -(r : ℤ) ≤ v i ∧ v i ≤ (r : ℤ) := by
  simp [cube, Fintype.mem_piFinset]

def sphere (n : ℕ) : Finset Point := (cube n).filter (fun v => Q v = (n : ℤ))

@[simp] theorem mem_sphere {v : Point} {n : ℕ} :
    v ∈ sphere n ↔ Q v = (n : ℤ) := by
  refine Finset.mem_filter.trans (and_iff_right_of_imp ?_)
  intro hv
  rw [mem_cube]
  intro i
  have h := sq_le_Q v i
  rw [hv] at h
  constructor
  · by_contra! h'
    have h1 : v i ≤ -(n : ℤ) - 1 := by omega
    nlinarith [mul_nonneg (show 0 ≤ -v i by omega) (show 0 ≤ -v i - 1 by omega)]
  · by_contra! h'
    have h1 : (n : ℤ) + 1 ≤ v i := by omega
    nlinarith [mul_nonneg (show 0 ≤ v i by omega) (show 0 ≤ v i - 1 by omega)]

theorem sphere_nonempty (n : ℕ) : (sphere n).Nonempty := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
  refine ⟨![(a : ℤ), (b : ℤ), (c : ℤ), (d : ℤ)], mem_sphere.mpr ?_⟩
  rw [Q_eq]
  change (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = (n : ℤ)
  exact_mod_cast h

theorem sphere_card_pos (n : ℕ) : 0 < (sphere n).card :=
  Finset.card_pos.mpr (sphere_nonempty n)

end Odd4
