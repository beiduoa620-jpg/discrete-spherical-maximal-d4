module

public import Odd4.Averages
public import Odd4.Finite.Kernel

/-!
# Finite Fourier form of the denominator weights

All phases in the variable `m` have period `256 R²`. When `v ∈ cube (4*R)`
and `R² ≤ n < 4R²`, the integer `m = Q v - n` satisfies `|m| ≤ 80 R²`.
Only in this interval do we need a support condition on `h`.

The normalising scalar of the delta identity is included in `h` and `H`.
The spatial factor is a product of averages of interval indicators. It is
identically one at all lattice points where the supported kernel can be nonzero.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset

def J (R : ℕ) : ℕ := R.log2 + 1

/-- Largest denominator assigned to the small-denominator estimate. -/
def smallCut (R : ℕ) : ℕ := R / (J R) ^ 2

/-- A complete set of signed frequencies of the finite Fourier expansion. -/
def freq (R : ℕ) : Finset ℤ :=
  Icc (-128 * (R : ℤ) ^ 2) (128 * (R : ℤ) ^ 2 - 1)

def phase (R : ℕ) (t m : ℤ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t * m / (256 * (R : ℂ) ^ 2))

/-- The physical weight, its Fourier coefficients, and the scalar used for
every denominator at a fixed scale. -/
structure Weights where
  h : ℕ → ℕ → ℤ → ℂ
  H : ℕ → ℕ → ℤ → ℂ
  c : ℕ → ℂ

/-- The estimates on the auxiliary weights are independent of the input
function, the chosen centre, the radius and the denominator. -/
structure WeightLaws (W : Weights) (A : ℝ) : Prop where
  one_le : 1 ≤ A
  c_bound : ∀ R : ℕ, 64 ≤ R → ‖W.c R‖ ≤ A
  expand : ∀ R q : ℕ, 64 ≤ R → 1 ≤ q → q ≤ 2 * R → ∀ m : ℤ,
    W.h R q m = ∑ t ∈ freq R, W.H R q t * phase R t m
  support : ∀ R q : ℕ, 64 ≤ R → 1 ≤ q → q ≤ 2 * R → ∀ m : ℤ,
    (R : ℤ) ^ 2 ≤ |m| → |m| ≤ 80 * (R : ℤ) ^ 2 → W.h R q m = 0
  decay : ∀ R q : ℕ, 64 ≤ R → 1 ≤ q → q ≤ 2 * R → ∀ t ∈ freq R,
    ‖W.H R q t‖ ≤ A / (1 + (q : ℝ) * |(t : ℝ)| / R) ^ 6
  near : ∀ R q : ℕ, 64 ≤ R → 1 ≤ q → q ≤ 2 * R → ∀ t : ℤ, |t| ≤ (R : ℤ) →
    ‖W.H R q t - W.c R‖ ≤ A * q * (1 + |(t : ℝ)|) / R

def ram (q : ℕ) (m : ℤ) : ℂ :=
  if h : q = 0 then 0 else
    have : NeZero q := ⟨h⟩
    Odd4.Finite.ram (m : ZMod q)

theorem ram_eq (q : ℕ) [NeZero q] (m : ℤ) :
    ram q m = Odd4.Finite.ram (m : ZMod q) := by
  simp [ram, NeZero.ne q]

def shiftBox (R : ℕ) : Finset ℤ := Icc (-((R / 128 : ℕ) : ℤ)) ((R / 128 : ℕ) : ℤ)

/-- Iteration of the average over a short interval of lattice shifts. -/
def windowStep (R : ℕ) : ℕ → ℤ → ℝ
  | 0, y => if 2 * |y| ≤ 7 * (R : ℤ) then 1 else 0
  | j + 1, y =>
    (∑ a ∈ shiftBox R, windowStep R j (y + a)) / ((shiftBox R).card : ℝ)

def B (R : ℕ) (y : ℤ) : ℝ := windowStep R 64 y

def window (R : ℕ) (v : Point) : ℝ := ∏ i, B R (v i)

/-- The spatial kernel of a single denominator. -/
def kernel (W : Weights) (R q n : ℕ) (v : Point) : ℂ :=
  (window R v : ℂ) * W.h R q (Q v - n) * ram q (Q v - n)

def D (W : Weights) (R q n : ℕ) (f : Point → ℂ) (x : Point) : ℂ :=
  ((R : ℂ) ^ 2 * ((sphere n).card : ℂ))⁻¹ *
    ∑ v ∈ cube (4 * R), kernel W R q n v * f (x - v)

def L (W : Weights) (R n : ℕ) (f : Point → ℂ) (x : Point) : ℂ :=
  ∑ q ∈ Icc 1 (smallCut R), D W R q n f x

def T (W : Weights) (R n : ℕ) (f : Point → ℂ) (x : Point) : ℂ :=
  ∑ q ∈ Ioc (smallCut R) (2 * R), D W R q n f x

end Odd4.Low
