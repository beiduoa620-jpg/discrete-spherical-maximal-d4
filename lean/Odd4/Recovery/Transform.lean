module

public import Odd4.Recovery.Statement
public import Odd4.Recovery.Bounds
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Integral change of coordinates for four independent directions

Take the adjugate of the matrix whose columns are the four directions.
An overall sign makes the common scale factor positive. This transform
is injective on the entire lattice. On the transformed image the steps
become coordinate steps, with no need to choose coset representatives.
-/

@[expose] public section

namespace Odd4.Recovery

open Finset Matrix Function

abbrev Mat := Matrix (Fin 4) (Fin 4) ℤ

lemma choose_sign {d : ℤ} (hd : d ≠ 0) : ∃ s : ℤ, |s| = 1 ∧ 0 < s*d := by
  rcases lt_or_gt_of_ne hd with h | h
  · exact ⟨-1,by simp,by simpa using h⟩
  · exact ⟨1,by simp,by simpa using h⟩

lemma Size.sum_four {B R m k : ℕ} (hB : 4 ≤ B) (f : Fin 4 → ℤ)
    (h : ∀ i, Size B R m k (f i)) : Size B R (m+1) k (∑ i, f i) := by
  unfold Size at h ⊢
  calc
    _ ≤ ∑ i, |f i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 4, (B : ℤ)^m * (R : ℤ)^k := sum_le_sum fun i _ => h i
    _ = 4 * ((B : ℤ)^m * (R : ℤ)^k) := by simp
    _ ≤ (B : ℤ) * ((B : ℤ)^m * (R : ℤ)^k) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hB) (by positivity)
    _ = _ := by rw [pow_succ',mul_assoc]

theorem det_bound {H : ℕ} (hH : 2 ≤ H) (M : Mat) (h : ∀ i j, |M i j| ≤ (H : ℤ)) :
    |M.det| ≤ (H : ℤ)^9 := by
  have hsign (σ : Equiv.Perm (Fin 4)) : |(↑(Equiv.Perm.sign σ) : ℤ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he <;> rw [he] <;> simp
  have hp (σ : Equiv.Perm (Fin 4)) :
      |(↑(Equiv.Perm.sign σ) : ℤ) * ∏ i, M (σ i) i| ≤ (H : ℤ)^4 := by
    rw [abs_mul,hsign,one_mul,Finset.abs_prod]
    exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => h (σ i) i)).trans (by simp)
  have h₂ : (2 : ℤ) ≤ H := by exact_mod_cast hH
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin 4), |(↑(Equiv.Perm.sign σ) : ℤ) * ∏ i, M (σ i) i| := by
      simpa using abs_sum_le_sum_abs
        (fun σ : Equiv.Perm (Fin 4) => (↑(Equiv.Perm.sign σ) : ℤ) * ∏ i, M (σ i) i) univ
    _ ≤ ∑ _ : Equiv.Perm (Fin 4), (H : ℤ)^4 := sum_le_sum (fun σ _ => hp σ)
    _ = 24 * (H : ℤ)^4 := by simp [Fintype.card_perm, Nat.factorial]
    _ ≤ (H : ℤ)^5 * (H : ℤ)^4 :=
      mul_le_mul_of_nonneg_right (le_trans (by decide : (24 : ℤ) ≤ 2^5)
        (pow_le_pow_left₀ (by decide) h₂ _)) (by positivity)
    _ = _ := by rw [← pow_add]

theorem adjugate_bound {H : ℕ} (hH : 2 ≤ H) (M : Mat)
    (h : ∀ i j, |M i j| ≤ (H : ℤ)) (i j : Fin 4) :
    |M.adjugate i j| ≤ (H : ℤ)^9 := by
  rw [Matrix.adjugate_apply]
  apply det_bound hH
  intro k l
  by_cases hkj : k = j
  · subst k
    by_cases hli : l = i
    · subst l
      simp
      omega
    · simp [Pi.single_eq_of_ne hli]
  · simpa [Matrix.updateRow_apply,hkj] using h k l

/-- The adjugate coordinates and the common positive integer step factor. -/
structure Transform (H : ℕ) (u : Fin 4 → Point) (T : Mat) (D : ℤ) : Prop where
  positive : 0 < D
  factor : D ≤ (H : ℤ)^9
  entries : ∀ i j, |T i j| ≤ (H : ℤ)^9
  inj : Injective T.mulVec
  direction : ∀ i j, (T *ᵥ u i) j = if j = i then D else 0

theorem exists_transform {H : ℕ} (hH : 2 ≤ H) {u : Fin 4 → Point}
    (hdet : (Matrix.of u).det ≠ 0) (hu : ∀ i, u i ∈ cube H) :
    ∃ (T : Mat) (D : ℤ), Transform H u T D := by
  let M : Mat := (Matrix.of u)ᵀ
  have hm : M.det ≠ 0 := by unfold M; rw [det_transpose]; exact hdet
  have hbound (i j : Fin 4) : |M i j| ≤ (H : ℤ) := abs_le.mpr (mem_cube.mp (hu j) i)
  obtain ⟨s,hs,hp⟩ := choose_sign hm
  let T := s • M.adjugate
  have hl : M * T = (s * M.det) • (1 : Mat) := by
    unfold T
    rw [Matrix.mul_smul,Matrix.mul_adjugate,smul_smul]
  have hr : T * M = (s * M.det) • (1 : Mat) := by
    unfold T
    rw [Matrix.smul_mul,Matrix.adjugate_mul,smul_smul]
  refine ⟨T,s*M.det,hp,?_,?_,?_,?_⟩
  · rw [← abs_of_pos hp,abs_mul,hs,one_mul]
    exact det_bound hH M hbound
  · intro i j
    change |s * M.adjugate i j| ≤ _
    rw [abs_mul,hs,one_mul]
    exact adjugate_bound hH M hbound i j
  · intro x y hxy
    have h := congrArg M.mulVec hxy
    rw [mulVec_mulVec,mulVec_mulVec,hl,smul_mulVec,smul_mulVec,one_mulVec,one_mulVec] at h
    exact (smul_right_inj hp.ne').mp h
  · intro i j
    have h := congrArg (fun A : Mat => A j i) hr
    simpa [Matrix.mul_apply, Matrix.mulVec_apply, dotProduct, Matrix.one_apply,
      Matrix.row, M,mul_ite] using h

end Odd4.Recovery
