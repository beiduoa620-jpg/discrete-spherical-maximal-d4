module

public import Odd4.Large.Reduction

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Large

/-!
# Passing from injective blocks to the enlarged box

An input block and an output block can be chosen independently. We sum
over the input blocks by Cauchy–Schwarz and add the energies of disjoint
output blocks. Thus the loss in squared energy is cubic in the block count.
-/

open Odd4.Low Odd4.Recovery Odd4.Finite

variable {R q : ℕ} {n : Point → ℕ} {E : Finset Point} {F : Point → ℂ} {K : ℝ}

/-- A bound for the finite operator restricted to an arbitrary pair
of blocks and an arbitrary pointwise contraction of the given input. -/
def BlockBound (R q : ℕ) [NeZero q] (E : Finset Point) (n : Point → ℕ)
    (F : Point → ℂ) (K : ℝ) : Prop :=
  ∀ X ⊆ E, Set.InjOn (residue q) ↑X →
  ∀ I ⊆ pad R, Set.InjOn (residue q) ↑I →
  ∀ g : Point → ℂ, (∀ y ∈ I, ‖g y‖ ≤ ‖F y‖) →
    ∑ x ∈ X, ‖V (liftInput q I g) (residue q x) (n x)‖ ^ 2 ≤ K

theorem BlockBound.nonneg [NeZero q] (h : BlockBound R q E n F K) : 0 ≤ K := by
  have he := h ∅ (empty_subset _) (by simp) ∅
    (empty_subset _) (by simp) F (fun _ _ => le_rfl)
  rwa [sum_empty] at he

def radiusMap (q : ℕ) (X : Finset Point) (n : Point → ℕ) (z : Vec q) : ZMod q :=
  n (Function.invFunOn (residue q) X z)

theorem radiusMap_apply {X : Finset Point} (hinj : Set.InjOn (residue q) ↑X)
    (n : Point → ℕ) {x : Point} (hx : x ∈ X) :
    radiusMap q X n (residue q x) = (n x : ZMod q) := by
  rw [radiusMap, hinj.leftInvOn_invFunOn hx]

theorem energy_image [NeZero q] {X : Finset Point} (hinj : Set.InjOn (residue q) ↑X)
    (n : Point → ℕ) (G : Vec q → ℂ) :
    ∑ x ∈ X, ‖V G (residue q x) (n x)‖ ^ 2 =
    ∑ z ∈ X.image (residue q), ‖V G z (radiusMap q X n z)‖ ^ 2 := by
  rw [sum_image hinj]
  exact sum_congr rfl fun _ hx => by rw [radiusMap_apply hinj n hx]

theorem BlockBound.pair [NeZero q] (h : BlockBound R q E n F K)
    {X I : Finset Point} (hx : X ⊆ E) (hx' : Set.InjOn (residue q) ↑X)
    (hi : I ⊆ pad R) (hi' : Set.InjOn (residue q) ↑I) :
    Controls X I (charKernel q n) F ((q : ℝ) ^ 6 * K) := by
  intro g hg
  simp_rw [← V_lift hi' g n]
  simp only [norm_mul, mul_pow, norm_pow, Complex.norm_natCast, ← mul_sum]
  rw [← pow_mul]
  exact mul_le_mul_of_nonneg_left (h X hx hx' I hi hi' g hg) (by positivity)

theorem BlockBound.input [NeZero q] (h : BlockBound R q E n F K)
    (hq : smallCut R < q) {X : Finset Point} (hx : X ⊆ E)
    (hx' : Set.InjOn (residue q) ↑X) :
    Controls X (pad R) (charKernel q n) F
      (((labels R).card : ℝ) ^ 2 * ((q : ℝ) ^ 6 * K)) := by
  intro g hg
  let z (a x : Point) := ∑ y ∈ pad R with block q y = a, charKernel q n x y * g y
  have hpair (a : Point) (_ : a ∈ labels R) :
      ∑ x ∈ X, ‖z a x‖ ^ 2 ≤ (q : ℝ) ^ 6 * K :=
    h.pair hx hx' (filter_subset _ _) (block_inj q (pad R) a) g
      (fun _ hy => hg _ (mem_filter.mp hy).1)
  have heq (x : Point) : (∑ a ∈ labels R, z a x) = ∑ y ∈ pad R, charKernel q n x y * g y :=
    sum_fiberwise_of_maps_to (g := block q) (fun _ hy => block_mem hq hy) _
  simpa only [heq] using sum_constant X (labels R) z _ hpair

theorem BlockBound.full [NeZero q] (h : BlockBound R q E n F K)
    (hq : smallCut R < q) (hE : ∀ x ∈ E, InBox R x) :
    Controls E (pad R) (charKernel q n) F
      (((labels R).card : ℝ) ^ 3 * ((q : ℝ) ^ 6 * K)) := by
  intro g hg
  have hmap : ∀ x ∈ E, block q x ∈ labels R :=
    fun x hx => block_mem hq (box_pad (hE x hx))
  rw [← sum_fiberwise_of_maps_to hmap]
  refine (sum_le_sum (g := fun _ => ((labels R).card : ℝ) ^ 2 * ((q : ℝ) ^ 6 * K))
    (fun a _ => h.input hq (filter_subset _ _) (block_inj q E a) g hg)).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]
  ring

end Odd4.Large
