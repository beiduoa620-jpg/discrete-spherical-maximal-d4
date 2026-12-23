module

public import Odd4.RationalMaps.Basic

/-!
# Degrees, formal partial derivatives and a regular point

The degree of a nonzero partial derivative drops by at least one. Over the
prime field a polynomial of degree below p with zero partial derivatives is
constant. The exceptional set is cut out by the pivot determinant.
-/

@[expose] public section

noncomputable section

namespace Odd4.RationalMaps

open Finset MvPolynomial

variable {m n p r D : ℕ} [Fact p.Prime]

theorem derivative_degree {P : Poly m p} (j : Fin m) {d : ℕ} (h : P.totalDegree ≤ d) :
    (pderiv j P).totalDegree ≤ d - 1 := by
  apply Finset.sup_le
  intro α hα
  have hP : α + Finsupp.single j 1 ∈ P.support := by
    rw [mem_support_iff] at hα ⊢
    rw [coeff_pderiv] at hα
    exact left_ne_zero_of_mul hα
  have hd := (le_totalDegree hP).trans h
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_single_index rfl] at hd
  exact Nat.le_sub_of_add_le hd

theorem derivative_strict {P : Poly m p} {j : Fin m} (h : pderiv j P ≠ 0) :
    (pderiv j P).totalDegree < P.totalDegree := by
  obtain ⟨α,hα⟩ := support_nonempty.mpr h
  have hP : α + Finsupp.single j 1 ∈ P.support := by
    rw [mem_support_iff] at hα ⊢
    rw [coeff_pderiv] at hα
    exact left_ne_zero_of_mul hα
  have hd := le_totalDegree hP
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_single_index rfl] at hd
  exact lt_of_le_of_lt (derivative_degree j le_rfl)
    (Nat.sub_lt (lt_of_lt_of_le (Nat.succ_pos _) hd) Nat.one_pos)

theorem constant_of_derivatives {P : Poly m p} (hdeg : P.totalDegree < p)
    (hd : ∀ j, pderiv j P = 0) : P = C (P.coeff 0) := by
  apply MvPolynomial.ext
  intro α
  rw [coeff_C]
  by_cases h : α = 0
  · simp [h]
  rw [ite_eq_right (Ne.symm h)]
  by_contra hn
  obtain ⟨j,hj⟩ := Finsupp.ne_iff.mp h
  change α j ≠ 0 at hj
  let β := α - Finsupp.single j 1
  have hb : β + Finsupp.single j 1 = α := Finsupp.sub_add_single_one_cancel hj
  have hv : β j + 1 = α j := by
    simpa only [Finsupp.add_apply, Finsupp.single_eq_same] using
      congrArg (fun v : Fin m →₀ ℕ ↦ v j) hb
  have hs : α j < p := lt_of_le_of_lt
    ((le_degreeOf_of_mem_support j (mem_support_iff.mpr hn)).trans (degreeOf_le_totalDegree P j))
    hdeg
  have hne : (α j : ZMod p) ≠ 0 :=
    mt (CharP.cast_eq_zero_iff (ZMod p) p _).mp
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hj) hs)
  have he := coeff_pderiv (i := j) P β
  rw [hd, hb, ← Nat.cast_succ, Nat.succ_eq_add_one, hv] at he
  exact (mul_ne_zero hn hne) he.symm

theorem degree_det (M : Matrix (Fin r) (Fin r) (Poly m p))
    (h : ∀ i j, (M i j).totalDegree ≤ D) : M.det.totalDegree ≤ r * D := by
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro σ _
  refine (totalDegree_mul _ _).trans ?_
  rw [← map_intCast (MvPolynomial.C : ZMod p →+* Poly m p), totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using
    (sum_le_sum (s := univ) fun i _ ↦ h (σ i) i)

theorem degree_minor {A B : Family m n p}
    (hA : ∀ i, (A i).totalDegree ≤ D) (hB : ∀ i, (B i).totalDegree ≤ D)
    (a : Fin r → Fin n) (b : Fin r → Fin m) :
    (minor A B a b).totalDegree ≤ r * (D+D) := by
  apply degree_det
  intro i j
  simp only [Matrix.submatrix_apply, jacobian, Matrix.of_apply]
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add (hB _)
      ((derivative_degree _ (hA _)).trans (Nat.sub_le _ _)))
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add (hA _)
      ((derivative_degree _ (hB _)).trans (Nat.sub_le _ _)))

theorem zeros_mul {P : Poly m p} (hP : P ≠ 0) :
    (univ.filter fun x ↦ eval x P = 0).card * p ≤ P.totalDegree * p^m := by
  have h := schwartz_zippel_totalDegree hP (univ : Finset (ZMod p))
  rw [Fintype.piFinset_univ, card_univ, ZMod.card] at h
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
  exact_mod_cast h

theorem zeros {P : Poly m p} (hm : 0 < m) (hP : P ≠ 0) :
    (univ.filter fun x ↦ eval x P = 0).card ≤ P.totalDegree * p^(m-1) := by
  apply le_of_mul_le_mul_right _ (Fact.out : p.Prime).pos
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hm]
  exact zeros_mul hP

theorem exists_nonzero {P : Poly m p} (hP : P ≠ 0) (hdeg : P.totalDegree < p) :
    ∃ x : Space m p, eval x P ≠ 0 := by
  by_contra! h
  have he := zeros_mul hP
  simp only [h, filter_true, card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card] at he
  rw [mul_comm] at he
  exact (not_lt_of_ge he) (Nat.mul_lt_mul_of_pos_right hdeg (Nat.pow_pos (Fact.out : p.Prime).pos))

theorem regular_point {A B : Family m n p}
    (hA : ∀ i, (A i).totalDegree ≤ D) (hB : ∀ i, (B i).totalDegree ≤ D)
    (hb : ∀ i, B i ≠ 0) (hp : m * (D+D) + n * D < p)
    {a : Fin r → Fin n} {b : Fin r → Fin m} (hm : minor A B a b ≠ 0) :
    ∃ x ∈ domain B, eval x (minor A B a b) ≠ 0 := by
  have hr : r ≤ m := by simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective b (minor_columns hm)
  have hprod : (∏ i, B i).totalDegree ≤ n*D := by
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using
      sum_le_sum (s := univ) fun i _ ↦ hB i
  have hn : minor A B a b * ∏ i, B i ≠ 0 :=
    mul_ne_zero hm (prod_ne_zero_iff.mpr fun i _ ↦ hb i)
  have hd := (totalDegree_mul (minor A B a b) (∏ i, B i)).trans
    (Nat.add_le_add ((degree_minor hA hB a b).trans (Nat.mul_le_mul_right _ hr)) hprod)
  obtain ⟨x,hx⟩ := exists_nonzero hn (hd.trans_lt hp)
  rw [map_mul, map_prod] at hx
  exact ⟨x, mem_domain.mpr (fun i ↦ prod_ne_zero_iff.mp (right_ne_zero_of_mul hx) i (mem_univ _)),
    left_ne_zero_of_mul hx⟩

end Odd4.RationalMaps
