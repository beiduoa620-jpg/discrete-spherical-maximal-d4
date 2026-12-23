module

public import Odd4.Low.OneDenominator

/-!
# Passing from a finite quotient to arbitrary finite sets of centres

For a finite set `E` and a maximum scale `M`, the values of the convolution
at the centres in `E` only use the lattice points in `sampleSet E M`.
Choose the modulus large enough to separate this set, then extend the
restricted input by zero. All bounds are uniform in the modulus.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset Odd4.Finite

def sampleSet (E : Finset Point) (M : ℕ) : Finset Point :=
  E ∪ E.biUnion (fun x => (cube (4 * M)).image (fun v => x - v))

theorem sampleSet_center {E : Finset Point} {M : ℕ} :
    E ⊆ sampleSet E M := subset_union_left

theorem sampleSet_shift {E : Finset Point} {R M : ℕ} {x v : Point}
    (hx : x ∈ E) (hR : R ≤ M) (hv : v ∈ cube (4 * R)) :
    x - v ∈ sampleSet E M := by
  refine mem_union_right _ (mem_biUnion.mpr ⟨x, hx, mem_image.mpr ⟨v, ?_, rfl⟩⟩)
  rw [mem_cube] at hv ⊢
  intro i
  have := hv i
  constructor <;> omega

theorem exists_injective_reduce (S : Finset Point) :
    ∃ N : ℕ, 0 < N ∧ Set.InjOn (reduce N) S := by
  let r := S.sup (fun x => (Q x).toNat)
  have hcube : S ⊆ cube r := by
    intro x hx
    apply mem_cube_of_Q_le
    have hxr : (Q x).toNat ≤ r := le_sup (f := fun y => (Q y).toNat) hx
    have h₁ : Q x ≤ (r : ℤ) := by omega
    have h₂ : (r : ℤ) ≤ (r : ℤ) ^ 2 := by
      rcases Nat.eq_zero_or_pos r with hr | hr
      · simp [hr]
      · have : (1 : ℤ) ≤ r := by omega
        nlinarith
    exact h₁.trans h₂
  refine ⟨2 * r + 1, Nat.succ_pos _, ?_⟩
  intro x hx y hy he
  funext i
  have hi : (x i : ZMod (2 * r + 1)) = (y i : ZMod (2 * r + 1)) := congrFun he i
  have hd := (ZMod.intCast_eq_intCast_iff _ _ _).mp hi |>.dvd
  have hx' := mem_cube.mp (hcube hx) i
  have hy' := mem_cube.mp (hcube hy) i
  exact (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; omega))).symm

variable {N M R : ℕ} {S E : Finset Point}

open Classical in
def embed {X : Type*} [Zero X] (N : ℕ) (S : Finset Point) (f : Point → X)
    (y : Vec N) : X :=
  if h : ∃ x ∈ S, reduce N x = y then f h.choose else 0

theorem embed_eq {X : Type*} [Zero X] (hinj : Set.InjOn (reduce N) S)
    (f : Point → X) {x : Point} (hx : x ∈ S) : embed N S f (reduce N x) = f x := by
  let h : ∃ y ∈ S, reduce N y = reduce N x := ⟨x, hx, rfl⟩
  rw [embed, dite_eq_left h, hinj h.choose_spec.1 hx h.choose_spec.2]

theorem embed_zero {X : Type*} [Zero X] (f : Point → X) {y : Vec N}
    (hy : y ∉ S.image (reduce N)) : embed N S f y = 0 := by
  rw [embed, dite_eq_right (fun h => hy (mem_image.mpr h))]

theorem embed_sum [NeZero N] {X : Type*} [Zero X]
    (hinj : Set.InjOn (reduce N) S) (f : Point → X) (g : X → ℝ) (hg : g 0 = 0) :
    ∑ y, g (embed N S f y) = ∑ x ∈ S, g (f x) := by
  have he : ∑ y ∈ S.image (reduce N), g (embed N S f y) = ∑ y, g (embed N S f y) := by
    refine sum_subset (subset_univ _) fun y _ hy => ?_
    rw [embed_zero f hy, hg]
  rw [← he, sum_image hinj]
  exact sum_congr rfl fun x hx => by rw [embed_eq hinj f hx]

theorem embed_energy_le [NeZero N] (hinj : Set.InjOn (reduce N) S)
    (f : Point → ℂ) (hf : Summable (fun x => ‖f x‖ ^ 2)) :
    ∑ y, ‖embed N S f y‖ ^ 2 ≤ ∑' x, ‖f x‖ ^ 2 := by
  rw [embed_sum hinj f (fun z => ‖z‖ ^ 2) (by simp)]
  exact hf.sum_le_tsum S fun _ _ => sq_nonneg _

theorem embed_norm_le [NeZero N] (hinj : Set.InjOn (reduce N) S)
    (f : Point → ℂ) (hf : Summable (fun x => ‖f x‖)) :
    ∑ y, ‖embed N S f y‖ ≤ ∑' x, ‖f x‖ := by
  rw [embed_sum hinj f (fun z => ‖z‖) norm_zero]
  exact hf.sum_le_tsum S fun _ _ => norm_nonneg _

theorem finiteD_embed [NeZero N] (hinj : Set.InjOn (reduce N) (sampleSet E M))
    (W : Weights) (q n : ℕ) (f : Point → ℂ) (hR : R ≤ M) {x : Point} (hx : x ∈ E) :
    finiteD W R q n (embed N (sampleSet E M) f) (reduce N x) = D W R q n f x := by
  rw [finiteD, convolve, D]
  refine congrArg (_ * ·) (sum_congr rfl fun v hv => ?_)
  rw [← reduce_sub, embed_eq hinj f (sampleSet_shift hx hR hv)]

theorem D_energy_bound {A : ℝ} {W : Weights} (hW : WeightLaws W A)
    {q : ℕ} (hR : 64 ≤ R) (hq : 1 ≤ q) (hq' : q ≤ 2 * R)
    (E : Finset Point) (n : Point → ℕ)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ R ^ 2 ≤ n x)
    (f : Point → ℂ) (hf : Summable (fun x => ‖f x‖ ^ 2)) :
    ∑ x ∈ E, ‖D W R q (n x) f x‖ ^ 2 ≤
      (denominatorCost A / (q : ℝ)) ^ 2 * ∑' y, ‖f y‖ ^ 2 := by
  obtain ⟨N, hN, hinj⟩ := exists_injective_reduce (sampleSet E R)
  have : NeZero N := ⟨hN.ne'⟩
  have hE : Set.InjOn (reduce N) E := hinj.mono sampleSet_center
  let n' := embed N E n
  let F := embed N (sampleSet E R) f
  have hn' (y : Vec N) (hy : y ∈ E.image (reduce N)) :
      Admissible (n' y) ∧ R ^ 2 ≤ n' y := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    dsimp only [n']
    rw [embed_eq hE n hx]
    exact hn x hx
  calc
    _ = ∑ y ∈ E.image (reduce N), ‖finiteD W R q (n' y) F y‖ ^ 2 := by
      rw [sum_image hE]
      refine sum_congr rfl fun x hx => ?_
      dsimp only [n', F]
      rw [embed_eq hE n hx, finiteD_embed hinj W q (n x) f le_rfl hx]
    _ ≤ _ := (finiteD_energy hW hR hq hq' _ n' hn' F).trans
      (mul_le_mul_of_nonneg_left (embed_energy_le hinj f hf) (sq_nonneg _))

/-- The one-denominator estimate of Proposition 2.1. The upper bound on
the squared radius is unnecessary in this estimate. -/
theorem D_energy {A : ℝ} {W : Weights} (hW : WeightLaws W A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R q : ℕ, 64 ≤ R → 1 ≤ q → q ≤ 2 * R →
      ∀ (E : Finset Point) (n : Point → ℕ),
      (∀ x ∈ E, Admissible (n x) ∧ R ^ 2 ≤ n x) →
      ∀ f : Point → ℂ, Summable (fun x => ‖f x‖ ^ 2) →
      (∑ x ∈ E, ‖D W R q (n x) f x‖ ^ 2) ≤
        (K / (q : ℝ)) ^ 2 * ∑' y, ‖f y‖ ^ 2 :=
  ⟨denominatorCost A, denominatorCost_nonneg (zero_le_one.trans hW.one_le),
    fun _ _ hR hq hq' => D_energy_bound hW hR hq hq'⟩

end Odd4.Low
