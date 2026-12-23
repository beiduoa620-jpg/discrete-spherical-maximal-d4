module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Rational maps over prime fields

A rational function is given by its numerator and nonzero denominator. The
rank is the largest order of a nonzero formal minor of the Jacobian after
multiplication of row i by Bᵢ². Each such row multiplication is invertible
over the fraction field. The minors are tested as polynomials before any
specialization at field points.
-/

@[expose] public section

noncomputable section

namespace Odd4.RationalMaps

open Finset MvPolynomial
open scoped Classical

abbrev Poly (m p : ℕ) := MvPolynomial (Fin m) (ZMod p)
abbrev Space (m p : ℕ) := Fin m → ZMod p
abbrev Family (m n p : ℕ) := Fin n → Poly m p

variable {m n p r D : ℕ} [Fact p.Prime]

/-- The common domain of the rational functions. -/
def domain (B : Family m n p) : Finset (Space m p) :=
  univ.filter fun x ↦ ∀ i, eval x (B i) ≠ 0

@[simp] theorem mem_domain {B : Family m n p} {x : Space m p} :
    x ∈ domain B ↔ ∀ i, eval x (B i) ≠ 0 := by
  simp only [domain, mem_filter, mem_univ, true_and]

/-- The values outside the domain are never counted. -/
def value (A B : Family m n p) (x : Space m p) : Space n p :=
  fun i ↦ eval x (A i) / eval x (B i)

theorem value_mul {A B : Family m n p} {x : Space m p} (hx : x ∈ domain B) (i : Fin n) :
    value A B x i * eval x (B i) = eval x (A i) :=
  div_mul_cancel₀ _ (mem_domain.mp hx i)

/-- Jacobian with row denominators cleared. -/
def jacobian (A B : Family m n p) : Matrix (Fin n) (Fin m) (Poly m p) :=
  Matrix.of fun i j ↦ B i * pderiv j (A i) - A i * pderiv j (B i)

/-- A determinant of r selected rows and columns. In order zero it is one. -/
def minor (A B : Family m n p) (a : Fin r → Fin n) (b : Fin r → Fin m) : Poly m p :=
  ((jacobian A B).submatrix a b).det

def HasMinor (A B : Family m n p) (r : ℕ) : Prop :=
  ∃ (a : Fin r → Fin n) (b : Fin r → Fin m), minor A B a b ≠ 0

/-- Formal Jacobian rank. Repeated rows or columns cannot give nonzero minors. -/
def rank (A B : Family m n p) : ℕ := Nat.findGreatest (HasMinor A B) m

theorem minor_columns {A B : Family m n p} {a : Fin r → Fin n} {b : Fin r → Fin m}
    (h : minor A B a b ≠ 0) : Function.Injective b := by
  intro i j he
  by_contra hn
  exact h (Matrix.det_zero_of_column_eq hn fun k ↦ by simp only [Matrix.submatrix_apply, he])

theorem minor_rows {A B : Family m n p} {a : Fin r → Fin n} {b : Fin r → Fin m}
    (h : minor A B a b ≠ 0) : Function.Injective a := by
  intro i j he
  by_contra hn
  exact h (Matrix.det_zero_of_row_eq hn (by ext k; simp only [Matrix.submatrix_apply, he]))

theorem rank_le (A B : Family m n p) : rank A B ≤ m := Nat.findGreatest_le _

theorem hasMinor_rank (A B : Family m n p) : HasMinor A B (rank A B) := by
  have h₀ : HasMinor A B 0 :=
    ⟨Fin.elim0, Fin.elim0, by rw [minor, Matrix.det_fin_zero]; exact one_ne_zero⟩
  exact Nat.findGreatest_spec (Nat.zero_le _) h₀

theorem minor_vanishes {A B : Family m n p} (hr : rank A B < r)
    (a : Fin r → Fin n) (b : Fin r → Fin m) : minor A B a b = 0 := by
  by_contra h
  have hm : r ≤ m := by simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective b (minor_columns h)
  exact (not_lt_of_ge (show r ≤ rank A B from Nat.le_findGreatest hm ⟨a,b,h⟩)) hr

/-- Precise form of Lemma 10.1 with the exceptional set chosen uniformly
over all target points. -/
def Statement : Prop :=
  ∀ m n D : ℕ, 0 < m → 0 < n → 0 < D → ∃ p₀ C : ℕ,
  ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ A B : Family m n p,
    (∀ i, (A i).totalDegree ≤ D) → (∀ i, (B i).totalDegree ≤ D) → (∀ i, B i ≠ 0) →
      ((domain B).image (value A B)).card ≤ C * p ^ rank A B ∧
      ∃ E : Finset (Space m p), E ⊆ domain B ∧ (domain B \ E).card ≤ C * p ^ (m-1) ∧
        ∀ y : Space n p, (E.filter fun x ↦ value A B x = y).card ≤ C * p ^ (m - rank A B)

end Odd4.RationalMaps
