module

public import Odd4.Low.CubeKernel
import Mathlib.Tactic.Positivity

/-!
# A uniform maximal cube estimate on finite quotients

For a choice of radii `r x`, let `A` denote the corresponding positive
averaging matrix. The overlap estimate gives a bound on `A * Aᵀ` by
the averaging matrix with radii `2*r x` and its transpose. Thus a bound
`K²` for the squared norm, uniform over all choices, improves to `32*K`.
A crude finite-dimensional bound starts the induction.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def cubeAvg (ι : Point →+ G) (r : G → ℕ) (f : G → ℝ) (x : G) : ℝ :=
  ∑ y, cubeKernel ι (r x) (x - y) * f y

def cubeAdj (ι : Point →+ G) (r : G → ℕ) (g : G → ℝ) (z : G) : ℝ :=
  ∑ x, cubeKernel ι (r x) (x - z) * g x

theorem cubeAvg_nonneg (ι : Point →+ G) (r : G → ℕ) {f : G → ℝ}
    (hf : ∀ x, 0 ≤ f x) (x : G) : 0 ≤ cubeAvg ι r f x :=
  sum_nonneg fun y _ => mul_nonneg (cubeKernel_nonneg _ _ _) (hf y)

theorem cubeAdj_pair (ι : Point →+ G) (r : G → ℕ) (f g : G → ℝ) :
    ∑ x, cubeAvg ι r f x * g x = ∑ z, f z * cubeAdj ι r g z := by
  simp only [cubeAvg, cubeAdj, sum_mul, mul_sum]
  rw [sum_comm]
  exact Fintype.sum_congr _ _ fun z => Fintype.sum_congr _ _ fun x => by ring

theorem cubeAdj_sq (ι : Point →+ G) (r : G → ℕ) {g : G → ℝ}
    (hg : ∀ x, 0 ≤ g x) :
    ∑ z, cubeAdj ι r g z ^ 2 ≤ 32 * ∑ x, g x * cubeAvg ι (fun x => 2 * r x) g x := by
  let K (x y : G) := 16 * cubeKernel ι (2 * r x) (x - y)
  have hsum : ∑ x, ∑ y, g x * g y * K x y =
      16 * ∑ x, g x * cubeAvg ι (fun x => 2 * r x) g x := by
    simp only [cubeAvg, mul_sum, K]
    exact Fintype.sum_congr _ _ fun x => Fintype.sum_congr _ _ fun y => by ring
  calc
    _ = ∑ x, ∑ y, g x * g y *
        ∑ z, cubeKernel ι (r x) (x - z) * cubeKernel ι (r y) (y - z) := by
      simp only [cubeAdj, sq, sum_mul_sum]
      simp only [mul_sum]
      rw [sum_comm]
      refine Fintype.sum_congr _ _ fun x => ?_
      rw [sum_comm]
      exact Fintype.sum_congr _ _ fun y => Fintype.sum_congr _ _ fun z => by ring
    _ ≤ ∑ x, ∑ y, g x * g y * (K x y + K y x) := by
      exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (cubeKernel_overlap ι (r y) (r x) x y)
          (mul_nonneg (hg x) (hg y))
    _ = _ := by
      simp only [mul_add, sum_add_distrib]
      rw [hsum, sum_comm (f := fun x y => g x * g y * K y x)]
      have he : ∑ y, ∑ x, g x * g y * K y x = ∑ y, ∑ x, g y * g x * K y x :=
        Fintype.sum_congr _ _ fun y => Fintype.sum_congr _ _ fun x => by rw [mul_comm (g x)]
      rw [he, hsum]
      ring

private def CubeBound (ι : Point →+ G) (C : ℝ) : Prop :=
  ∀ (r : G → ℕ) (f : G → ℝ), (∀ x, 0 ≤ f x) →
    ∑ x, cubeAvg ι r f x ^ 2 ≤ C * ∑ x, f x ^ 2

private theorem cubeBound_mono {ι : Point →+ G} {C D : ℝ} (h : CubeBound ι C)
    (hC : C ≤ D) : CubeBound ι D := fun r f hf =>
  (h r f hf).trans (mul_le_mul_of_nonneg_right hC (sum_nonneg fun _ _ => sq_nonneg _))

private theorem cubeBound_card (ι : Point →+ G) :
    CubeBound ι (Fintype.card G : ℝ) := by
  intro r f hf
  have he : 0 ≤ ∑ x, f x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hp (x : G) : cubeAvg ι r f x ≤ Real.sqrt (∑ y, f y ^ 2) := by
    calc
      _ ≤ ∑ y, cubeKernel ι (r x) (x - y) * Real.sqrt (∑ z, f z ^ 2) :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (Real.le_sqrt_of_sq_le (single_le_sum (f := fun z => f z ^ 2) (fun _ _ => sq_nonneg _)
            (mem_univ y))) (cubeKernel_nonneg _ _ _)
      _ = _ := by rw [← sum_mul, cubeKernel_mass, one_mul]
  refine (sum_le_sum (fun x (_ : x ∈ univ) =>
    pow_le_pow_left₀ (cubeAvg_nonneg ι r hf x) (hp x) 2)).trans_eq ?_
  rw [Real.sq_sqrt he, sum_const, nsmul_eq_mul, card_univ]

private theorem cubeBound_improve {ι : Point →+ G} {K : ℝ}
    (hK : 0 ≤ K) (h : CubeBound ι (K ^ 2)) :
    CubeBound ι (32 * K) := by
  intro r f hf
  let g := cubeAvg ι r f
  let r' (x : G) := 2 * r x
  have hg := cubeAvg_nonneg ι r hf
  have he : 0 ≤ ∑ x, g x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hf₂ : 0 ≤ ∑ x, f x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hpair : ∑ x, g x * cubeAvg ι r' g x ≤ K * ∑ x, g x ^ 2 := by
    have hpos : 0 ≤ ∑ x, g x * cubeAvg ι r' g x :=
      sum_nonneg fun x _ => mul_nonneg (hg x) (cubeAvg_nonneg ι r' hg x)
    apply (sq_le_sq₀ hpos (mul_nonneg hK he)).mp
    refine (sum_mul_sq_le_sq_mul_sq univ g (cubeAvg ι r' g)).trans ?_
    refine (mul_le_mul_of_nonneg_left (h r' g hg) he).trans_eq ?_
    ring
  have hsq : (∑ x, g x ^ 2) ^ 2 ≤ (32 * K * ∑ x, f x ^ 2) * ∑ x, g x ^ 2 := by
    calc
      _ = (∑ z, f z * cubeAdj ι r g z) ^ 2 := by
        rw [← cubeAdj_pair]
        simp only [g, sq]
      _ ≤ (∑ x, f x ^ 2) * ∑ z, cubeAdj ι r g z ^ 2 :=
        sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (∑ x, f x ^ 2) * (32 * (K * ∑ x, g x ^ 2)) :=
        mul_le_mul_of_nonneg_left ((cubeAdj_sq ι r hg).trans
          (mul_le_mul_of_nonneg_left hpair (by norm_num))) hf₂
      _ = _ := by ring
  change (∑ x, g x ^ 2) ≤ _
  rcases he.eq_or_lt with hz | hpos
  · rw [← hz]
    positivity
  rw [sq] at hsq
  exact (mul_le_mul_iff_left₀ hpos).mp hsq

private theorem cubeBound_reduce (ι : Point →+ G) (k : ℕ) (hk : CubeBound ι ((k : ℝ) ^ 2)) :
    CubeBound ι ((34 : ℝ) ^ 2) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h : k ≤ 34
    · exact cubeBound_mono hk (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h) _)
    have hk' : (34 : ℝ) < k := by exact_mod_cast (lt_of_not_ge h)
    refine ih (k - 1) (by omega) (cubeBound_mono
      (cubeBound_improve (Nat.cast_nonneg _) hk) ?_)
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    nlinarith

/-- Uniform in the finite group, in the homomorphism, and in the chosen radii. -/
theorem cubeAvg_energy (ι : Point →+ G) (r : G → ℕ) (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x, cubeAvg ι r f x ^ 2 ≤ (34 : ℝ) ^ 2 * ∑ x, f x ^ 2 := by
  have hk : (Fintype.card G : ℝ) ≤ (Fintype.card G : ℝ) ^ 2 :=
    le_self_pow₀ (by exact_mod_cast (Fintype.card_pos (α := G))) (by decide)
  exact cubeBound_reduce ι (Fintype.card G) (cubeBound_mono (cubeBound_card ι) hk) r f hf

end Odd4.Low
