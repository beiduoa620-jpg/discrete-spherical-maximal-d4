module

public import Odd4.Large.Phases
public import Odd4.Endpoint

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Large

/-!
# Translating the support of a spherical kernel

A centre in the half-open box [0,R)⁴ uses only input points in [-3R,4R)⁴.
All operations in the transferred estimates can therefore be finite sums.
-/

open Odd4.Low Odd4.Recovery

def pad (R : ℕ) : Finset Point :=
  Fintype.piFinset fun _ => Ico (-(3 * (R : ℤ))) (4 * (R : ℤ))

@[simp] theorem mem_pad {R : ℕ} {y : Point} :
    y ∈ pad R ↔ ∀ i, -(3 * (R : ℤ)) ≤ y i ∧ y i < 4 * (R : ℤ) := by
  simp [pad, Fintype.mem_piFinset]

theorem pad_cube (R : ℕ) : pad R ⊆ cube (4 * R) := by
  intro y hy
  rw [mem_cube]
  intro i
  have h := mem_pad.mp hy i
  push_cast
  omega

theorem box_pad {R : ℕ} {x : Point} (hx : InBox R x) : x ∈ pad R := by
  rw [mem_pad]
  intro i
  have := hx i
  omega

theorem sub_mem_cube {R : ℕ} {x y : Point} (hx : InBox R x) (hy : y ∈ pad R) :
    x - y ∈ cube (4 * R) := by
  rw [mem_cube]
  intro i
  have h1 := hx i
  have h2 := mem_pad.mp hy i
  rw [Pi.sub_apply]
  push_cast
  omega

theorem sub_mem_pad {R : ℕ} {x v : Point} (hx : InBox R x) (hv : v ∈ cube (3 * R)) :
    x - v ∈ pad R := by
  rw [mem_pad]
  intro i
  have h1 := hx i
  have h2 := mem_cube.mp hv i
  rw [Pi.sub_apply]
  push_cast at h2
  omega

theorem sphere_mem_three {R n : ℕ} (hn : n ≤ 4 * R ^ 2) {v : Point} (hv : v ∈ sphere n) :
    v ∈ cube (3 * R) := by
  apply mem_cube_of_Q_le
  rw [mem_sphere.mp hv]
  have he : (n : ℤ) ≤ 4 * (R : ℤ) ^ 2 := by exact_mod_cast hn
  push_cast
  nlinarith [sq_nonneg (R : ℤ)]

theorem sphere_input {R n : ℕ} {x v : Point} (hx : InBox R x)
    (hn : n ≤ 4 * R ^ 2) (hv : v ∈ sphere n) :
    x - v ∈ pad R := sub_mem_pad hx (sphere_mem_three hn hv)

/-- A form of (2.4) with the sum over input points instead of displacements. -/
theorem D_local {W : Weights} {A : ℝ} (hW : WeightLaws W A)
    {R q n : ℕ} (hR : 64 ≤ R) (hq : 1 ≤ q) (hq' : q ≤ 2 * R)
    {x : Point} (hx : InBox R x) (hn : n ≤ 4 * R ^ 2) (f : Point → ℂ) :
    D W R q n f x = ((R : ℂ) ^ 2 * ((sphere n).card : ℂ))⁻¹ *
      ∑ y ∈ pad R, ram q (Q (x - y) - n) * W.h R q (Q (x - y) - n) * f y := by
  unfold D
  congr 1
  let V := (pad R).image (fun y => x - y)
  have hinj : Function.Injective (fun y : Point => x - y) := by
    intro a b he
    simpa using he
  have vh : V ⊆ cube (4 * R) := by
    intro v hv
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    exact sub_mem_cube hx hy
  have hv0 (v : Point) (_hv : v ∈ cube (4 * R)) (hnot : v ∉ V) :
      kernel W R q n v * f (x - v) = 0 := by
    have ho : v ∉ cube (3 * R) := fun h =>
      hnot (mem_image.mpr ⟨x - v, sub_mem_pad hx h, sub_sub_cancel _ _⟩)
    rw [kernel_zero_of_not_mem_three hW hR hq hq' hn ho, zero_mul]
  rw [← sum_subset vh hv0, sum_image hinj.injOn]
  refine sum_congr rfl (fun y hy => ?_)
  rw [kernel_eq_of_support hW hR hq hq' hn (sub_mem_cube hx hy), sub_sub_cancel, mul_comm
    (W.h R q (Q (x - y) - n))]

def charKernel (q : ℕ) (n : Point → ℕ) (x y : Point) : ℂ := ram q (Q (x - y) - n x)

def weightKernel (W : Weights) (R q : ℕ) (n : Point → ℕ) (x y : Point) : ℂ :=
  charKernel q n x y * W.h R q (Q (x - y) - n x)

end Odd4.Large
