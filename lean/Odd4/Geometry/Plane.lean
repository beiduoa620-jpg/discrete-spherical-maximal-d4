module

public import Odd4.Geometry.Slice
public import Odd4.Geometry.Signs

/-!
# Restricting a quadratic equation to an affine plane

The integral identity `m • x = w + a(x) • u + b(x) • v` parametrizes the
points in the plane. Substitution gives a two-variable equation after
multiplication by `m²`. Since `m ≠ 0`, its two integer parameters determine
the original point.
-/

@[expose] public section

namespace Odd4.Geometry

open Odd4.Recovery Finset

/-- An integral quadratic condition on the points under consideration.
The constant coefficient can be any integer. -/
structure Equation (P R : ℕ) (A : Form) (l : Point) (c : ℤ) (S : Finset Point) : Prop where
  symm : Symmetric A
  matrix : MatSize P R 2 A
  linear : VecSize P R 3 1 l
  box : ∀ x ∈ S, VecSize P R 1 1 x
  eqn : ∀ x ∈ S, quad A l c x = 0

/-- Integral coordinates for an affine plane with controlled directions. -/
structure Plane (P R : ℕ) (S : Finset Point) (u v w : Point) (m : ℤ)
    (a b : Point → ℤ) : Prop where
  nonzero : m ≠ 0
  scalar : Size P R 141 0 m
  first : VecSize P R 70 0 u
  second : VecSize P R 70 0 v
  base : VecSize P R 150 1 w
  coeffA : ∀ x ∈ S, Size P R 80 1 (a x)
  coeffB : ∀ x ∈ S, Size P R 80 1 (b x)
  rep : ∀ x ∈ S, m • x = w + a x • u + b x • v

/-- Linear coefficient of a direction in the cleared equation. -/
def slope (A : Form) (l w : Point) (m : ℤ) (u : Point) : ℤ :=
  2 * bil A w u + m * lin l u

variable {P R : ℕ} {A : Form} {l u v w : Point} {c m : ℤ}
variable {S T : Finset Point} {a b : Point → ℤ}

lemma Equation.mono (h : Equation P R A l c S) (ht : T ⊆ S) : Equation P R A l c T :=
  ⟨h.symm,h.matrix,h.linear,fun x hx => h.box x (ht hx),fun x hx => h.eqn x (ht hx)⟩

private lemma Equation.slope_size (h : Equation P R A l c S) (p : Budget P R)
    (hw : VecSize P R 150 1 w) (hm : Size P R 141 0 m)
    (hu : VecSize P R 70 0 u) : Size P R 250 1 (slope A l w m u) := by
  have h₂ : Size P R 1 0 2 := by simpa [Size] using (show (2 : ℤ) ≤ P by exact_mod_cast p.two)
  have h₁ := h₂.mul (h.matrix.bil_size hw hu p.four)
  have h₀ := hm.mul (h.linear.lin_size hu p.four)
  exact (h₁.add h₀ p.two).enlarge p.one (by decide)

private lemma expand_equation {x : Point} {s t : ℤ} (hs : Symmetric A)
    (he : quad A l c x = 0) (hx : m • x = w + s • u + t • v) :
    bil A u u * s^2 + 2 * bil A u v * s * t + bil A v v * t^2 +
      slope A l w m u * s + slope A l w m v * t +
      (bil A w w + m*lin l w + m^2*c) = 0 := by
  have h : bil A (m • x) (m • x) + m * lin l (m • x) + m^2*c = 0 := by
    rw [bil_smul_left,bil_smul_right,lin_smul]
    rw [quad_eq] at he
    linear_combination m^2 * he
  rw [hx] at h
  simp only [bil_add_left,bil_add_right,bil_smul_left,bil_smul_right,lin_add,lin_smul] at h
  rw [hs.swap u w,hs.swap v w,hs.swap v u] at h
  unfold slope
  linear_combination h

theorem Plane.slice (z : Plane P R S u v w m a b) (p : Budget P R)
    (h : Equation P R A l c S) :
    Slice P R S a b (bil A u u) (bil A u v) (bil A v v)
      (slope A l w m u) (slope A l w m v) (bil A w w + m*lin l w + m^2*c) := by
  refine ⟨?_,z.coeffA,z.coeffB,?_,?_,?_,h.slope_size p z.base z.scalar z.first,
    h.slope_size p z.base z.scalar z.second,?_⟩
  · intro x hx y hy he₁ he₂
    apply (smul_right_inj z.nonzero).mp
    rw [z.rep _ hx,z.rep _ hy,he₁,he₂]
  · exact (h.matrix.bil_size z.first z.first p.four).enlarge p.one (by decide)
  · exact (h.matrix.bil_size z.first z.second p.four).enlarge p.one (by decide)
  · exact (h.matrix.bil_size z.second z.second p.four).enlarge p.one (by decide)
  · intro x hx
    exact expand_equation h.symm (h.eqn _ hx) (z.rep _ hx)

/-- An affine plane with definite restriction meets the quadratic level
in at most a fixed power of the divisor bound. -/
theorem Plane.definite (z : Plane P R S u v w m a b) (p : Budget P R)
    (h : Equation P R A l c S) (hd : Definite A u v) : S.card ≤ P^3 :=
  (z.slice p h).definite p hd

theorem Plane.mixed (z : Plane P R S u v w m a b) (p : Budget P R)
    (h : Equation P R A l c S) (hu : bil A u u ≠ 0)
    (hv : InKernel A v) (hl : lin l v ≠ 0) : S.card^2 ≤ P^85 * R := by
  apply (z.slice p h).mixed p hu ((h.symm.swap u v).trans (hv _)) (hv _)
  rw [slope,h.symm.swap w v,hv _,mul_zero,zero_add]
  exact mul_ne_zero z.nonzero hl

end Odd4.Geometry
