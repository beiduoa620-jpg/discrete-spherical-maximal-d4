module

public import Odd4.RationalMaps.Direction

/-!
# Determination by derivatives along the selected columns

Differentiate H·δP = P·δH at a regular point x. Assuming the derivatives
of P through order k vanish at x, only the top-order terms in H·δP remain.
They express a derivative of order k+1 involving the extra column in terms
of derivatives in which this column is replaced by a selected one.
-/

@[expose] public section

noncomputable section

namespace Odd4.RationalMaps

open Finset MvPolynomial

variable {m n p r : ℕ}

theorem Direction.Preserves.vanish [Fact p.Prime] {v : Direction m r p} {P H : Poly m p}
    (hv : v.Preserves P H) (x : Space m p) (hΔ : eval x v.pivot ≠ 0)
    (hH : eval x H ≠ 0) (w : List (Fin m))
    (hprev : ∀ u : List (Fin m), u.length ≤ w.length → eval x (diff u P) = 0)
    (hsel : ∀ i, eval x (diff (v.selected i :: w) P) = 0) :
    eval x (diff (v.extra :: w) P) = 0 := by
  have he : H * v.pivot * pderiv v.extra P +
      (∑ i, H * v.weights i * pderiv (v.selected i) P) = v.apply H * P := by
    rw [mul_comm (v.apply H), ← show H * v.apply P = P * v.apply H from hv]
    simp only [Direction.apply, mul_add, mul_sum, mul_assoc]
  have hlead (i : Fin m) (G : Poly m p) :
      eval x (diff w (G * pderiv i P)) = eval x G * eval x (diff (i :: w) P) := by
    rw [diff]
    exact diff_leading _ _ _ _ (fun u hu ↦ hprev (i::u) (by simpa using hu))
  have hr : eval x (diff w (v.apply H * P)) = 0 := by
    rw [diff_leading _ _ _ _ (fun u hu ↦ hprev u hu.le), hprev w le_rfl, mul_zero]
  have hz := congrArg (fun G ↦ eval x (diff w G)) he
  simp only [diff_add, diff_sum, map_add, map_sum, hlead, hsel, mul_zero, sum_const_zero,
    add_zero, hr, map_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hH hΔ)

variable [Fact p.Prime] {A B : Family m n p} {a : Fin r → Fin n} {b : Fin r → Fin m}
  {P Q H : Poly m p} {x : Space m p}

/-- Induct first on the order and then on the number of directions still
to be replaced by selected ones. -/
theorem vanish_of_selected
    (hΔ : eval x (minor A B a b) ≠ 0) (hH : eval x H ≠ 0)
    (hv : ∀ j, (tangent A B a b j).Preserves P H)
    (hsel : ∀ u : List (Fin r), u.length < p → eval x (diff (u.map b) P) = 0) :
    ∀ w : List (Fin m), w.length < p → eval x (diff w P) = 0 := by
  have h (k : ℕ) (hk : k < p) :
      ∀ (v : List (Fin m)) (u : List (Fin r)), v.length + u.length = k →
        eval x (diff (v ++ u.map b) P) = 0 := by
    induction k using Nat.strong_induction_on with
    | ind k ihk =>
      intro v
      induction v with
      | nil =>
        intro u he
        simp only [List.length_nil, zero_add] at he
        exact hsel u (he.trans_lt hk)
      | cons j v ih =>
        intro u he
        rw [List.length_cons] at he
        refine (hv j).vanish x hΔ hH (v ++ u.map b) ?_ ?_
        · intro w hw
          rw [List.length_append, List.length_map] at hw
          have hlt : w.length < k := by omega
          simpa only [List.map_nil, List.append_nil] using
            ihk w.length hlt (hlt.trans hk) w [] (by simp)
        · intro i
          have hh := ih (i::u) (by rw [List.length_cons]; omega)
          rw [List.map_cons, diff_perm List.perm_middle] at hh
          exact hh
  intro w hw
  simpa only [List.map_nil,List.append_nil] using h w.length hw w [] (by simp)

/-- Equation (10.3) in mixed-derivative coordinates at a regular point. -/
theorem selected_jet_injective
    (hΔ : eval x (minor A B a b) ≠ 0) (hH : eval x H ≠ 0)
    (hp : P.totalDegree < p) (hq : Q.totalDegree < p)
    (hv : ∀ j, (tangent A B a b j).Preserves P H)
    (hw : ∀ j, (tangent A B a b j).Preserves Q H)
    (he : jet p b x P = jet p b x Q) : P = Q := by
  apply sub_eq_zero.mp
  exact zero_of_diff x _ ((totalDegree_sub P Q).trans_lt (max_lt hp hq)) le_rfl
    (vanish_of_selected hΔ hH (fun j ↦ (hv j).sub (hw j)) (diff_selected he))

end Odd4.RationalMaps
