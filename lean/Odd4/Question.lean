module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Question

/-!
# The original question

This file imports only mathlib. It defines the spheres as sets by the
four coordinates, uses counting measure and takes the supremum over
all positive odd squared radii. The answer is proved in Odd4.Answer.
-/

abbrev Lattice := Fin 4 → ℤ

def squaredLength (v : Lattice) : ℤ :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2

def points (n : ℕ) : Set Lattice := {v | squaredLength v = (n : ℤ)}

def r4 (n : ℕ) : ℕ := (points n).ncard

def average (n : ℕ) (f : Lattice → ℂ) (x : Lattice) : ℂ :=
  (1 / (r4 n : ℂ)) * ∑' v : Lattice, if squaredLength v = (n : ℤ) then f (x-v) else 0

def M (f : Lattice → ℂ) (x : Lattice) : ℝ :=
  ⨆ n : {n : ℕ // 0 < n ∧ Odd n}, ‖average n.val f x‖

def Endpoint : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : Lattice → ℂ, Summable (fun x => ‖f x‖ ^ 2) →
    ∀ t : ℝ, 0 < t →
      {x | M f x > t}.Finite ∧
      ({x | M f x > t}.ncard : ℝ) ≤ C / t ^ 2 * ∑' x, ‖f x‖ ^ 2

def K (E : Finset Lattice) (n : Lattice → ℕ) (y : Lattice) : ℝ :=
  ∑ x ∈ E, if squaredLength (x-y) = (n x : ℤ) then 1 / (r4 (n x) : ℝ) else 0

def Dual : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (E : Finset Lattice) (n : Lattice → ℕ),
    (∀ x ∈ E, 0 < n x ∧ Odd (n x)) →
      Summable (fun y => K E n y ^ 2) ∧
        (∑' y, K E n y ^ 2) ≤ C * E.card


end Odd4.Question

