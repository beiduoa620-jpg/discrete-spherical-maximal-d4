module

public import Odd4.Averages
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Weighted

/-!
# The weighted statements, including nonsummable sequences

We express all strong and weak operator bounds by finite tests. A test
chooses a finite set of centres E and at each x in E a single valuation
j(x) and a single positive odd part a(x). Thus an estimate automatically
has to hold uniformly over all finite truncations of the supremum. This
formulation works even when the pointwise supremum can be infinite.

All constants in this file bound p-th powers of norms.
-/

/-- The class of squared radii with exact 2-adic valuation j. -/
def Val (j n : ℕ) : Prop := ∃ a : ℕ, Odd a ∧ n = 2^j * a

/-- The supremum of finite sums is the p-th power of the sequence norm. -/
def SeqStrong (w : ℕ → ℝ) (p B : ℝ) : Prop :=
  ∀ I : Finset ℕ, (∑ j ∈ I, w j ^ p) ≤ B

def SeqWeak (w : ℕ → ℝ) (p B : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ I : Finset ℕ, (∀ j ∈ I, t < w j) →
    t ^ p * I.card ≤ B

/-- With b = true we remove one largest summand from the average of |f|. -/
def value (b : Bool) (n : ℕ) (f : Point → ℂ) (x : Point) : ℝ :=
  if b then trim n (fun y => ‖f y‖) x else ‖avg n f x‖

@[simp] lemma value_true (n : ℕ) (f : Point → ℂ) (x : Point) :
    value true n f x = trim n (fun y => ‖f y‖) x := rfl

@[simp] lemma value_false (n : ℕ) (f : Point → ℂ) (x : Point) :
    value false n f x = ‖avg n f x‖ := rfl

lemma value_nonneg (b : Bool) (n : ℕ) (f : Point → ℂ) (x : Point) :
    0 ≤ value b n f x := by
  cases b
  · exact norm_nonneg _
  · exact trim_nonneg n (fun y => norm_nonneg (f y)) x

def StrongBound (b : Bool) (w : ℕ → ℝ) (p C : ℝ) : Prop :=
  ∀ f : Point → ℂ, Summable (fun y => ‖f y‖ ^ p) →
    ∀ (E : Finset Point) (j a : Point → ℕ), (∀ x ∈ E, Odd (a x)) →
      (∑ x ∈ E, (w (j x) * value b (2 ^ j x * a x) f x) ^ p) ≤
        C * ∑' y, ‖f y‖ ^ p

def WeakBound (w : ℕ → ℝ) (p C : ℝ) : Prop :=
  ∀ f : Point → ℂ, Summable (fun y => ‖f y‖ ^ p) →
    ∀ t : ℝ, 0 < t → ∀ (E : Finset Point) (j a : Point → ℕ),
      (∀ x ∈ E, Odd (a x)) →
      (∀ x ∈ E, t < w (j x) * ‖avg (2 ^ j x * a x) f x‖) →
      t ^ p * E.card ≤ C * ∑' y, ‖f y‖ ^ p

/-- Uniform constants comparing the p-th powers of two extended norms. -/
def Comparable (A B : (ℕ → ℝ) → ℝ → Prop) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ w : ℕ → ℝ, (∀ j, 0 ≤ w j) →
    ∀ D : ℝ, 0 ≤ D → (B w D → A w (K * D)) ∧ (A w D → B w (K * D))

/-- Theorem 17.1. -/
def Statement : Prop :=
  Comparable (fun w => WeakBound w 2) (fun w => SeqStrong w 2) ∧
  Comparable (fun w => StrongBound true w 2) (fun w => SeqStrong w 2) ∧
  ∀ p : ℝ, 2 < p →
    Comparable (fun w => StrongBound false w p) (fun w => SeqStrong w p) ∧
    Comparable (fun w => StrongBound true w p) (fun w => SeqStrong w p) ∧
    Comparable (fun w => WeakBound w p) (fun w => SeqWeak w p)

def StrongUpper (b : Bool) (p : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ w : ℕ → ℝ, (∀ j, 0 ≤ w j) → ∀ D : ℝ, 0 ≤ D →
    SeqStrong w p D → StrongBound b w p (K * D)

def StrongLower (b : Bool) (p : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ w : ℕ → ℝ, (∀ j, 0 ≤ w j) → ∀ D : ℝ, 0 ≤ D →
    StrongBound b w p D → SeqStrong w p (K * D)

def WeakUpper (p : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ w : ℕ → ℝ, (∀ j, 0 ≤ w j) → ∀ D : ℝ, 0 ≤ D →
    SeqWeak w p D → WeakBound w p (K * D)

def WeakLower (p : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ w : ℕ → ℝ, (∀ j, 0 ≤ w j) → ∀ D : ℝ, 0 ≤ D →
    WeakBound w p D → SeqWeak w p (K * D)

def WeakUpperTwo : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ w : ℕ → ℝ, (∀ j, 0 ≤ w j) → ∀ D : ℝ, 0 ≤ D →
    SeqStrong w 2 D → WeakBound w 2 (K * D)

def WeakLowerTwo : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ w : ℕ → ℝ, (∀ j, 0 ≤ w j) → ∀ D : ℝ, 0 ≤ D →
    WeakBound w 2 D → SeqStrong w 2 (K * D)


end Odd4.Weighted

