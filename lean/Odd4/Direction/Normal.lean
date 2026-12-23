module

public import Odd4.Recovery.Transform

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Direction

/-!
# A normal vector at a removable point

Start with the four unit vectors. Replace the rows successively by
good directions, keeping the determinant nonzero. At the first failed
replacement, the cofactors of that row give the common normal.
-/

open Odd4.Recovery Matrix

variable {R B : ℕ} {E : Finset Point} {n : Point → ℕ} {x w : Point}

theorem short_row {M : Mat} (hb : 2 ≤ B) (hm : ∀ i, M i ∈ cube B)
    (i : Fin 4) (hd : M.det ≠ 0) :
    ∃ w : Point, 0 < Q w ∧ Q w ≤ (B : ℤ) ^ 20 ∧
      ∀ u : Point, dotProduct w u = (M.updateRow i u).det := by
  let w : Point := Mᵀ.adjugate i
  have he (u : Point) : dotProduct w u = (M.updateRow i u).det := by
    rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec]
    rfl
  have hw : w ≠ 0 := by
    intro hz
    have h := he (M i)
    rw [hz, zero_dotProduct, updateRow_eq_self] at h
    exact hd h.symm
  have hw' : 0 < Q w := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
    exact (sq_pos_of_ne_zero hj).trans_le (sq_le_Q w j)
  refine ⟨w,hw',?_,he⟩
  have hh : ∀ i j, |Mᵀ i j| ≤ (B : ℤ) := fun i j => abs_le.mpr (mem_cube.mp (hm j) i)
  calc
    _ ≤ ∑ _j : Fin 4, ((B : ℤ)^9)^2 := by
      apply sum_le_sum
      intro j _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (adjugate_bound hb _ hh i j) _
    _ = 4 * (B : ℤ) ^ 18 := by norm_num [← pow_mul]
    _ ≤ (B : ℤ)^2 * (B : ℤ)^18 := by
      have hb' : (2 : ℤ) ≤ B := by exact_mod_cast hb
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = _ := by rw [← pow_add]

structure Normal (R B : ℕ) (E : Finset Point) (n : Point → ℕ) (x w : Point) : Prop where
  pos : 0 < Q w
  short : Q w ≤ (B : ℤ) ^ 20
  perp : ∀ u, Good R B E n x u → dotProduct w u = 0

theorem normal_exists (hb : 2 ≤ B) (h : ¬FullAt R B E n x) :
    ∃ w, Normal R B E n x w := by
  by_contra hn
  have extend (k : ℕ) (hk : k ≤ 4) :
      ∃ M : Mat, M.det ≠ 0 ∧ (∀ i, M i ∈ cube B) ∧
        ∀ i : Fin 4, i.val < k → Good R B E n x (M i) := by
    induction k with
    | zero =>
      refine ⟨1,by simp,?_,by simp⟩
      intro i
      apply mem_cube.mpr
      intro j
      rw [Matrix.one_apply]
      split <;> omega
    | succ k ih =>
      obtain ⟨M,hd,hm,hg⟩ := ih (by omega)
      let i : Fin 4 := ⟨k,hk⟩
      obtain ⟨w,hp,hs,he⟩ := short_row hb hm i hd
      have hf : ∃ u, Good R B E n x u ∧ dotProduct w u ≠ 0 := by
        by_contra! he'
        exact hn ⟨w,hp,hs,he'⟩
      obtain ⟨u,hu,hw⟩ := hf
      rw [he u] at hw
      refine ⟨M.updateRow i u,hw,?_,?_⟩
      · intro j
        by_cases hji : j = i
        · rw [hji,updateRow_self]
          exact hu.2.1
        · rw [updateRow_ne hji]
          exact hm j
      · intro j hj
        by_cases hji : j = i
        · rw [hji,updateRow_self]
          exact hu
        · rw [updateRow_ne hji]
          exact hg j (lt_of_le_of_ne (Nat.le_of_lt_succ hj) (fun he => hji (Fin.ext he)))
  obtain ⟨M,hd,_,hg⟩ := extend 4 le_rfl
  exact h ⟨M,hd,fun i => hg i i.isLt⟩


end Odd4.Direction
