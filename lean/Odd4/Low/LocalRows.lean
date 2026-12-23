module

public import Odd4.Low.LocalError
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# One order with varying scales

The functions projected onto `mask s N γ` are independent of the selected
scale. For each fixed row the complete grid operator can therefore act on
one linear combination of these functions at every scale.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset Odd4.Finite

variable {s N : ℕ} [NeZero s] [NeZero N] {E : Finset (Vec N)}
  {k n : Vec N → ℕ} {W : Weights} {A : ℝ}

theorem localValues_rows {P : Type*} [Fintype P] (s : ℕ) [NeZero s] (t : ℤ)
    (hR : ∀ x ∈ E, 64 ≤ 2 ^ k x) (hs : ∀ x ∈ E, Short (2 ^ k x) t s)
    (c : P → Exact s → ℂ) {D : ℝ} (hc : ∀ γ, ∑ p, ‖c p γ‖ ^ 2 ≤ D) (f : Vec N → ℂ) :
    ∑ p, ∑ x ∈ E, ‖∑ γ, c p γ * localValues s (2 ^ k x) t f x γ‖ ^ 2 ≤
      (heatCost * halfGain t) ^ 2 * (D * maskMass s f) := by
  let F (p : P) (x : Vec N) := ∑ γ, c p γ * action (mask s N γ) f x
  have hg (p : P) (x : Vec N) :
      ∑ γ, c p γ * localValues s (2 ^ k x) t f x γ =
        gridAct (2 ^ k x) t s (F p) x := by
    unfold localValues gridAct F
    rw [action_sum_input]
  have hst (x) (hx : x ∈ E) : (s : ℝ) * time t ≤ (2 : ℝ) ^ k x := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      short_grid_range (by positivity : 0 < 2 ^ k x) (hs x hx)
  have hF : ∑ p, ∑ x, ‖F p x‖ ^ 2 ≤ D * maskMass s f := by
    rw [maskMass_eq]
    simpa only [mul_one] using action_rows_energy (mask s N) f c zero_le_one hc
      (sum_mask_single_order s)
  simp only [hg]
  refine (sum_le_sum (fun p _ => gridAct_maximal s t E k hR hst (F p))).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hF (sq_nonneg _)

theorem localValues_rowBound (s : ℕ) [NeZero s] (t : ℤ)
    (hR : ∀ x ∈ E, 64 ≤ 2 ^ k x) (hs : ∀ x ∈ E, Short (2 ^ k x) t s)
    (f : Vec N → ℂ) :
    RowBound E (fun x => localValues s (2 ^ k x) t f x)
      ((heatCost * halfGain t) ^ 2 * (16 * maskMass s f)) := by
  intro u v _ _ a b t₀ _
  let c (p : ZMod u × ZMod v) (γ : Exact s) :=
    C p.1 (a γ) * K p.2 (t₀ : ZMod v) (b γ)
  have hc (γ : Exact s) : ∑ p, ‖c p γ‖ ^ 2 ≤ 16 / ((u : ℝ) * v) ^ 2 := by
    rw [Fintype.sum_prod_type]
    exact row_coeff_energy (a γ) (b γ) t₀
  calc
    _ ≤ ∑ x ∈ E, ∑ p : ZMod u × ZMod v,
        ‖∑ γ, c p γ * localValues s (2 ^ k x) t f x γ‖ ^ 2 := by
      refine sum_le_sum fun x _ => ?_
      rw [Fintype.sum_prod_type]
      exact rowMax_sq_le a b _ _
    _ ≤ _ := by
      rw [sum_comm]
      exact (localValues_rows s t hR hs c hc f).trans_eq (by ring)

theorem localOrder_energy {S : ℕ} (hS : 0 < S) (hs₁ : S ≤ s) (hs₂ : s < 2 * S)
    (t : ℤ) (hR : ∀ x ∈ E, 64 ≤ 2 ^ k x)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ (2 ^ k x) ^ 2 ≤ n x)
    (hs : ∀ x ∈ E, Short (2 ^ k x) t s) (f : Vec N → ℂ) :
    ∑ x ∈ E, ‖scaleCoeff (2 ^ k x) (n x) *
      localOrder s (2 ^ k x) (active (2 ^ k x) t) t (n x) f x‖ ^ 2 ≤
      (4 * divisorCost * root4 S / S) ^ 2 *
        ((heatCost * halfGain t) ^ 2 * (16 * maskMass s f)) := by
  obtain ⟨j, v, hv, hsv⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne s)
  have hv' : 0 < v := by obtain ⟨l, hl⟩ := hv; omega
  have : NeZero v := ⟨hv'.ne'⟩
  have hvs : v ≤ s := by rw [hsv]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hcost := sqrt_divisors_bound hv' (hvs.trans hs₂.le)
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hs' : (S : ℝ) ≤ s := by exact_mod_cast hs₁
  have hd := divisorCost_pos
  have hr := root4_nonneg S
  have hK : 0 ≤ (heatCost * halfGain t) ^ 2 * (16 * maskMass s f) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (maskMass_nonneg _ _))
  have hweight : 4 * Real.sqrt v.divisors.card / s ≤ 4 * divisorCost * root4 S / S := by
    rw [mul_assoc (4 : ℝ) divisorCost]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hcost (by norm_num : (0 : ℝ) ≤ 4)) hS' hs'
  simp only [localOrder_eq]
  refine (order_energy_uniform j hv hsv (fun x => localValues s (2 ^ k x) t f x)
    (n := n) (c := fun x => scaleCoeff (2 ^ k x) (n x))
    (fun x hx => (hn x hx).1.pos.ne')
    (fun x hx => scaleCoeff_le_rho (hn x hx).1 (hn x hx).2)
    (fun x => active (2 ^ k x) t) hK (localValues_rowBound s t hR hs f)).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hweight 2) hK

def localPiece (W : Weights) (k n : Vec N → ℕ) (f : Vec N → ℂ)
    (t : ℤ) (s : ℕ) (x : Vec N) : ℂ :=
  if t ∈ shortTimes (2 ^ k x) ∧ s ∈ shortOrders (2 ^ k x) t then
    W.c (2 ^ k x) * phase (2 ^ k x) t (-(n x : ℤ)) *
      (scaleCoeff (2 ^ k x) (n x) * localOrder s (2 ^ k x) (active (2 ^ k x) t) t (n x) f x)
  else 0

def localBandCost (A : ℝ) := 16 * A * divisorCost * heatCost

theorem localBandCost_nonneg (hA : 0 ≤ A) : 0 ≤ localBandCost A :=
  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA) divisorCost_pos.le) heatCost_pos.le

theorem localPiece_energy (hW : WeightLaws W A)
    {S : ℕ} (hS : 0 < S) (hs₁ : S ≤ s) (hs₂ : s < 2 * S)
    (t : ℤ) (hR : ∀ x ∈ E, 64 ≤ 2 ^ k x)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ (2 ^ k x) ^ 2 ≤ n x) (f : Vec N → ℂ) :
    ∑ x ∈ E, ‖localPiece W k n f t s x‖ ^ 2 ≤
      (localBandCost A * halfGain t * (root4 S / S)) ^ 2 * maskMass s f := by
  let P (x : Vec N) := t ∈ shortTimes (2 ^ k x) ∧ s ∈ shortOrders (2 ^ k x) t
  let U := E.filter P
  have hs (x) (hx : x ∈ U) : Short (2 ^ k x) t s := (mem_filter.mp (mem_filter.mp hx).2.2).2
  have hu : U ⊆ E := filter_subset _ _
  let F (x : Vec N) := scaleCoeff (2 ^ k x) (n x) *
    localOrder s (2 ^ k x) (active (2 ^ k x) t) t (n x) f x
  have hF := localOrder_energy hS hs₁ hs₂ t (E := U) (k := k) (n := n)
    (fun x hx => hR x (hu hx)) (fun x hx => hn x (hu hx)) hs f
  calc
    _ = ∑ x ∈ U, ‖localPiece W k n f t s x‖ ^ 2 := by
      symm
      refine sum_subset hu (fun x hx hx' => ?_)
      have hnP : ¬ P x := fun h => hx' (mem_filter.mpr ⟨hx, h⟩)
      rw [localPiece, ite_eq_right hnP, norm_zero]
      norm_num
    _ ≤ ∑ x ∈ U, A ^ 2 * ‖F x‖ ^ 2 := by
      refine sum_le_sum fun x hx => ?_
      rw [localPiece, ite_eq_left (mem_filter.mp hx).2, norm_mul, norm_mul, norm_phase,
        mul_one, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hW.c_bound _ (hR x (hu hx))) 2) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left hF (sq_nonneg A)).trans_eq ?_
      unfold localBandCost
      ring

end Odd4.Low
