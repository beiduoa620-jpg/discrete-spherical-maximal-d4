module

public import Odd4.RationalMaps.Degree

/-!
# Mixed derivatives at a point in characteristic p

A polynomial of total degree below d≤p is determined by the values of all
derivative words of length below d at one point. Partial derivatives commute.
A list of r allowed directions therefore requires at most d^r entries, indexed
by the counts of occurrences of each direction.
-/

@[expose] public section

noncomputable section

namespace Odd4.RationalMaps

open Finset MvPolynomial
open scoped Classical

variable {m p r d : ℕ}

def diff : List (Fin m) → Poly m p → Poly m p
  | [], P => P
  | i::w, P => diff w (pderiv i P)

theorem diff_add (w : List (Fin m)) (P Q : Poly m p) :
    diff w (P+Q) = diff w P + diff w Q := by
  induction w generalizing P Q with
  | nil => rfl
  | cons i w ih => simp only [diff, map_add, ih]

theorem diff_sub (w : List (Fin m)) (P Q : Poly m p) :
    diff w (P-Q) = diff w P - diff w Q := by
  induction w generalizing P Q with
  | nil => rfl
  | cons i w ih => simp only [diff, map_sub, ih]

theorem diff_sum {ι : Type*} (w : List (Fin m)) (s : Finset ι) (P : ι → Poly m p) :
    diff w (∑ i ∈ s, P i) = ∑ i ∈ s, diff w (P i) := by
  induction w generalizing P with
  | nil => rfl
  | cons i w ih => simp only [diff, map_sum, ih]

theorem diff_perm {u v : List (Fin m)} (h : u.Perm v) (P : Poly m p) :
    diff u P = diff v P := by
  induction h generalizing P with
  | nil => rfl
  | cons i _ ih => exact ih (pderiv i P)
  | swap i j w => simp only [diff, pderiv_comm i j]
  | trans _ _ ih₁ ih₂ => exact (ih₁ _).trans (ih₂ _)

/-- If the derivatives below the order of w vanish, differentiating P times Q
gives only one surviving term at x. -/
theorem diff_leading (x : Space m p) (w : List (Fin m)) (P Q : Poly m p)
    (h : ∀ v : List (Fin m), v.length < w.length → eval x (diff v Q) = 0) :
    eval x (diff w (P * Q)) = eval x P * eval x (diff w Q) := by
  induction w generalizing P Q with
  | nil => exact map_mul _ _ _
  | cons i w ih =>
    have h₁ (v : List (Fin m)) (hv : v.length < w.length) : eval x (diff v Q) = 0 :=
      h v (lt_trans hv (by simp))
    have h₂ (v : List (Fin m)) (hv : v.length < w.length) :
        eval x (diff v (pderiv i Q)) = 0 := h (i::v) (by simpa using hv)
    rw [diff, pderiv_mul, diff_add, map_add, ih _ _ h₁, h w (by simp), mul_zero,
      zero_add, ih _ _ h₂, diff]

theorem zero_of_diff [Fact p.Prime] (x : Space m p) (P : Poly m p) (hdeg : P.totalDegree < d)
    (hd : d ≤ p) (h : ∀ w : List (Fin m), w.length < d → eval x (diff w P) = 0) :
    P = 0 := by
  induction d generalizing P with
  | zero => exact (Nat.not_lt_zero _ hdeg).elim
  | succ d ih =>
    have hder (j : Fin m) : pderiv j P = 0 := by
      by_contra hn
      have hlt := lt_of_lt_of_le (derivative_strict hn) (Nat.le_of_lt_succ hdeg)
      apply hn
      exact ih _ hlt (Nat.le_of_succ_le hd) fun w hw ↦ h (j::w) (by simpa using hw)
    have hconst := constant_of_derivatives (hdeg.trans_le hd) hder
    have hx : eval x P = 0 := h [] (Nat.succ_pos _)
    rw [hconst, eval_C] at hx
    exact hconst.trans (by rw [hx,map_zero])

/-- Fix an ordering for each attainable list of multiplicities. -/
def order (e : Fin r → Fin d) : List (Fin r) :=
  if h : ∃ w : List (Fin r), ∀ i, w.count i = (e i).val then h.choose else []

theorem order_of_word (w : List (Fin r)) (hw : w.length < d) :
    ∃ e : Fin r → Fin d, (order e).Perm w := by
  let e (i : Fin r) : Fin d := ⟨w.count i, lt_of_le_of_lt List.count_le_length hw⟩
  have h : ∃ u : List (Fin r), ∀ i, u.count i = (e i).val := ⟨w, fun _ ↦ rfl⟩
  refine ⟨e, List.perm_iff_count.mpr ?_⟩
  rw [order, dite_eq_left h]
  exact h.choose_spec

def jet (d : ℕ) (b : Fin r → Fin m) (x : Space m p) (P : Poly m p)
    (e : Fin r → Fin d) : ZMod p :=
  eval x (diff ((order e).map b) P)

/-- Equality of two tables implies that all selected mixed derivatives of
their difference vanish to the indicated order. -/
theorem diff_selected {b : Fin r → Fin m} {x : Space m p} {P Q : Poly m p}
    (h : jet d b x P = jet d b x Q) (w : List (Fin r)) (hw : w.length < d) :
    eval x (diff (w.map b) (P-Q)) = 0 := by
  obtain ⟨e,he⟩ := order_of_word w hw
  rw [← diff_perm (he.map b), diff_sub, map_sub, sub_eq_zero]
  exact congrFun h e

theorem jet_injective [Fact p.Prime] {P Q : Poly m p} {x : Space m p} (hd : d ≤ p)
    (hp : P.totalDegree < d) (hq : Q.totalDegree < d)
    (h : jet d id x P = jet d id x Q) : P = Q := by
  apply sub_eq_zero.mp
  refine zero_of_diff x (P-Q) ((totalDegree_sub _ _).trans_lt (max_lt hp hq)) hd ?_
  intro w hw
  simpa only [List.map_id] using diff_selected h w hw

end Odd4.RationalMaps
