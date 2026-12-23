module

public import Odd4.Recovery.Transform
public import Odd4.Recovery.Expansion

/-!
# Returning to the original lattice coordinates

The coefficients of the quadratic are pulled back under an integral
linear map. Adding the transpose symmetrizes the matrix and multiplies
the denominator by two. The common factor from the transformed ordinates
is included in the final denominator.
-/

@[expose] public section

namespace Odd4.Recovery

open Matrix Finset

variable {B R : ℕ} {f : Point → ℤ} {T : Mat} {D : ℤ} {X : Finset Point}

private def pullMatrix (T : Mat) (A : Fin 4 → Point) (i j : Fin 4) : ℤ :=
  ∑ k, ∑ l, A k l * T k i * T l j

private def pullLinear (T : Mat) (l : Point) (i : Fin 4) : ℤ := ∑ k, l k * T k i

private theorem pull_quad (T : Mat) (A : Fin 4 → Point) (l : Point) (c : ℤ) (x : Point) :
    quad (pullMatrix T A) (pullLinear T l) c x = quad A l c (T *ᵥ x) := by
  unfold quad
  congr 2
  · calc
      _ = ∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4,
          A q.1 q.2 * T q.1 p.1 * T q.2 p.2 * x p.1 * x p.2 := by
        simp only [pullMatrix,Fintype.sum_prod_type,sum_mul]
      _ = ∑ q : Fin 4 × Fin 4, ∑ p : Fin 4 × Fin 4,
          A q.1 q.2 * T q.1 p.1 * T q.2 p.2 * x p.1 * x p.2 := sum_comm
      _ = _ := by
        simp only [Fintype.sum_prod_type,Matrix.mulVec_apply,dotProduct,Matrix.row]
        refine sum_congr rfl (fun k _ => sum_congr rfl (fun j _ => ?_))
        conv_rhs => lhs; rw [Finset.mul_sum]
        rw [Finset.sum_mul]
        refine sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]
        exact sum_congr rfl (fun t _ => by ring)
  · simp only [pullLinear,Matrix.mulVec_apply,Matrix.row,dotProduct,Finset.mul_sum,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

private theorem symm_quad (s : ℤ) (A : Fin 4 → Point) (l : Point) (c : ℤ) (x : Point) :
    quad (fun i j => s * (A i j + A j i)) (fun i => (2*s)*l i) ((2*s)*c) x =
      (2*s) * quad A l c x := by
  have htranspose :
      (∑ i, ∑ j, A j i * x i * x j) = ∑ i, ∑ j, A i j * x i * x j := by
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
  have hq : (∑ i, ∑ j, s * (A i j + A j i) * x i * x j) =
      (2*s) * ∑ i, ∑ j, A i j * x i * x j := by
    calc
      _ = s * ∑ i, ∑ j, (A i j + A j i) * x i * x j := by
        simp only [Finset.mul_sum,mul_assoc]
      _ = _ := by simp only [add_mul, sum_add_distrib,htranspose]; ring
  unfold quad
  rw [hq, mul_add (2*s), mul_add (2*s)]
  simp only [Finset.mul_sum,mul_assoc]

private lemma pullMatrix_bound (hB : 4 ≤ B)
    (hT : ∀ i j, Size B R 1 0 (T i j)) {A : Fin 4 → Point}
    (hA : ∀ i j, Size B R 1 0 (A i j)) (i j : Fin 4) :
    Size B R 5 0 (pullMatrix T A i j) :=
  Size.sum_four hB _ fun k => Size.sum_four hB _ fun l =>
    ((hA k l).mul (hT k i)).mul (hT l j)

private lemma pullLinear_bound (hB : 4 ≤ B)
    (hT : ∀ i j, Size B R 1 0 (T i j)) {l : Point}
    (hl : ∀ i, Size B R 1 1 (l i)) (i : Fin 4) :
    Size B R 3 1 (pullLinear T l i) :=
  Size.sum_four hB _ fun k => (hl k).mul (hT k i)

/-- Symmetrize the result and incorporate the transformed ordinate factor. -/
theorem pullback {n : Point → ℕ} (hB : 4 ≤ B) (hD : 0 < D) (hDb : D ≤ (B : ℤ))
    (hT : ∀ i j, |T i j| ≤ (B : ℤ))
    (hlink : ∀ x ∈ X, f (T *ᵥ x) = D * (n x : ℤ))
    (h : IntegralQuad B R (X.image T.mulVec) f) :
    Fits R (B^6) X n := by
  obtain ⟨d,A,l,c,hd,hdb,hA,hl,hc,he⟩ := h
  obtain ⟨s,hs,hsp⟩ := choose_sign hd
  have hB₁ : 1 ≤ B := by omega
  have hB₂ : 2 ≤ B := by omega
  have hT' (i j) : Size B R 1 0 (T i j) := by simpa [Size] using hT i j
  have hs' : Size B R 0 0 s := by simp [Size,hs]
  have h₂ : Size B R 1 0 (2*s) := by simp [Size, abs_mul, hs]; omega
  have hd' : Size B R 1 0 d := by simpa [Size] using hdb
  have hD' : Size B R 1 0 D := by simpa [Size,abs_of_pos hD] using hDb
  have hp : 0 < 2*s*d*D := by rw [mul_assoc 2 s d]; positivity
  let M := pullMatrix T A
  let L := pullLinear T l
  refine ⟨fun i j => s * (M i j + M j i),fun i => (2*s) * L i,(2*s)*c,(2*s*d*D).toNat,
    by omega,?_,?_,?_,?_,?_,?_⟩
  · have hb := (((h₂.mul hd').mul hD').enlarge hB₁ (by decide : 1+1+1 ≤ 6)).abs_le
    rw [abs_of_pos hp,← Nat.cast_pow] at hb
    omega
  · intro i j
    exact congrArg (s * ·) (add_comm _ _)
  · intro i j
    have hij := pullMatrix_bound hB hT' hA i j
    have hji := pullMatrix_bound hB hT' hA j i
    rw [Nat.cast_pow]
    exact (hs'.mul (hij.add hji hB₂)).abs_le
  · intro i
    have hi := pullLinear_bound hB hT' hl i
    rw [Nat.cast_pow,mul_comm (R : ℤ)]
    exact ((h₂.mul hi).enlarge hB₁ (by decide : 1+3 ≤ 6)).abs_le_one
  · rw [Nat.cast_pow,mul_comm ((R : ℤ)^2)]
    exact (h₂.mul hc).enlarge hB₁ (by decide : 1+1 ≤ 6)
  · intro x hx
    have hq := he (T *ᵥ x) (mem_image_of_mem _ hx)
    rw [hlink _ hx] at hq
    rw [Int.toNat_of_nonneg hp.le, symm_quad, pull_quad, ← hq]
    ring

end Odd4.Recovery
