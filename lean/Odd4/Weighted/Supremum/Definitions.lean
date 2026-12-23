module

public import Odd4.Weighted.Statement
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# The actual maximal operators with valuation weights

The supremum is taken in the extended nonnegative reals, so it is
defined even for unbounded weights. Each positive squared radius has
the form `2^j*a` with `a` odd. We also give a formula indexed directly
by squared radii using the exponent of 2 in the prime factorization.
-/

@[expose] public section

noncomputable section

namespace Odd4.Weighted

open Finset
open scoped ENNReal

/-- The full weighted maximal operator for `b = false` and its
one-deletion analogue for `b = true`. -/
def maximal (b : Bool) (w : ℕ → ℝ) (f : Point → ℂ) (x : Point) : ℝ≥0∞ :=
  ⨆ j : ℕ, ⨆ a : {a : ℕ // Odd a},
    ENNReal.ofReal (w j * value b (2^j * a.val) f x)

/-- Strong operator bound, with the constant on the `p`th powers of norms. -/
def StrongActual (b : Bool) (w : ℕ → ℝ) (p C : ℝ) : Prop :=
  ∀ f : Point → ℂ, Summable (fun y => ‖f y‖^p) →
    (∑' x, (maximal b w f x)^p) ≤ ENNReal.ofReal (C * ∑' y, ‖f y‖^p)

/-- Every strict positive level set of the weighted maximal function
is finite, and its cardinality satisfies the weak operator bound. -/
def WeakActual (w : ℕ → ℝ) (p C : ℝ) : Prop :=
  ∀ f : Point → ℂ, Summable (fun y => ‖f y‖^p) →
    ∀ t : ℝ, 0 < t →
      let S := {x | ENNReal.ofReal t < maximal false w f x}
      S.Finite ∧ t^p * (S.ncard : ℝ) ≤ C * ∑' y, ‖f y‖^p

lemma factorization_two {a : ℕ} (ha : Odd a) (j : ℕ) :
    (2^j * a).factorization 2 = j := by
  rw [Nat.factorization_mul (by positivity) ha.pos.ne',Nat.prime_two.factorization_pow,
    Finsupp.add_apply,Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd ha.not_two_dvd_nat,add_zero]

theorem val_iff_factorization {j n : ℕ} : Val j n ↔ 0 < n ∧ n.factorization 2 = j := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨mul_pos (by positivity) ha.pos,factorization_two ha j⟩
  · rintro ⟨hn,hj⟩
    obtain ⟨k,a,ha,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
    rw [factorization_two ha] at hj
    exact ⟨a,ha,by rw [hj]⟩

theorem maximal_eq_positive (b : Bool) (w : ℕ → ℝ) (f : Point → ℂ) (x : Point) :
    maximal b w f x =
      ⨆ n : {n : ℕ // 0 < n},
        ENNReal.ofReal (w (n.val.factorization 2) * value b n.val f x) := by
  unfold maximal
  apply le_antisymm
  · apply iSup₂_le
    intro j a
    refine le_iSup_of_le ⟨2^j*a.val,mul_pos (by positivity) a.property.pos⟩ ?_
    dsimp only
    rw [factorization_two a.property]
  · apply iSup_le
    rintro ⟨n,hn⟩
    obtain ⟨j,a,ha,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
    refine le_iSup₂_of_le j ⟨a,ha⟩ ?_
    dsimp only
    rw [factorization_two ha]

theorem le_maximal (b : Bool) (w : ℕ → ℝ) (f : Point → ℂ) (x : Point)
    (j : ℕ) {a : ℕ} (ha : Odd a) :
    ENNReal.ofReal (w j * value b (2^j*a) f x) ≤ maximal b w f x :=
  le_iSup₂ (f := fun j (a : {a : ℕ // Odd a}) =>
    ENNReal.ofReal (w j * value b (2^j*a.val) f x)) j ⟨a,ha⟩

theorem lt_maximal_iff (b : Bool) (w : ℕ → ℝ) (f : Point → ℂ) (x : Point)
    {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal t < maximal b w f x ↔
      ∃ j a : ℕ, Odd a ∧ t < w j * value b (2^j*a) f x := by
  simp only [maximal,lt_iSup_iff,ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht]
  constructor
  · rintro ⟨j,⟨a,ha⟩,h⟩
    exact ⟨j,a,ha,h⟩
  · rintro ⟨j,a,ha,h⟩
    exact ⟨j,⟨a,ha⟩,h⟩

end Odd4.Weighted
