module

public import Odd4.Low.OrderEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Fourier energy for a family of multipliers

For the matrix `c p γ`, an upper bound on the squared norm of every column
and a bound for `∑ γ, ‖m γ ξ‖` suffice. Weighted Cauchy–Schwarz is applied
before summing over the rows `p`, so no cardinality of the frequency family
is lost.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset Odd4.Finite

variable {Γ P : Type*} [Fintype Γ] [Fintype P] {N : ℕ} [NeZero N]

def mass (m : Γ → Vec N → ℂ) (f : Vec N → ℂ) : ℝ :=
  (∑ ξ, (∑ γ, ‖m γ ξ‖) * ‖ft f ξ‖ ^ 2) / (N : ℝ) ^ 4

theorem mass_nonneg (m : Γ → Vec N → ℂ) (f : Vec N → ℂ) : 0 ≤ mass m f :=
  div_nonneg (sum_nonneg fun _ _ => mul_nonneg
    (sum_nonneg fun _ _ => norm_nonneg _) (sq_nonneg _)) (by positivity)

theorem sum_coeff_sq_le (c : P → Γ → ℂ) (m : Γ → ℂ) {B D : ℝ} (hB : 0 ≤ B)
    (hc : ∀ γ, ∑ p, ‖c p γ‖ ^ 2 ≤ D) (hm : ∑ γ, ‖m γ‖ ≤ B) :
    ∑ p, ‖∑ γ, c p γ * m γ‖ ^ 2 ≤ D * B * ∑ γ, ‖m γ‖ := by
  calc
    _ ≤ ∑ p, B * ∑ γ, ‖c p γ‖ ^ 2 * ‖m γ‖ := by
      refine sum_le_sum fun p _ => ?_
      refine (Large.weighted_point univ (fun γ => ‖m γ‖) (fun γ => c p γ * m γ)
        (fun γ => ‖c p γ‖ ^ 2 * ‖m γ‖) (fun _ _ => norm_nonneg _) ?_ ?_).trans ?_
      · intro γ _
        rw [norm_mul]
        exact le_of_eq (by ring)
      · exact fun _ _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)
      · exact mul_le_mul_of_nonneg_right hm
          (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (norm_nonneg _))
    _ ≤ _ := by
      rw [← mul_sum, sum_comm, mul_comm D B, mul_assoc, mul_sum _ _ D]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun γ _ => by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hc γ) (norm_nonneg _)) hB

theorem action_rows_energy (m : Γ → Vec N → ℂ) (f : Vec N → ℂ)
    (c : P → Γ → ℂ) {B D : ℝ} (hB : 0 ≤ B)
    (hc : ∀ γ, ∑ p, ‖c p γ‖ ^ 2 ≤ D) (hm : ∀ ξ, ∑ γ, ‖m γ ξ‖ ≤ B) :
    ∑ p, ∑ x, ‖∑ γ, c p γ * action (m γ) f x‖ ^ 2 ≤ D * B * mass m f := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have he (p : P) :
      (N : ℝ) ^ 4 * ∑ x, ‖∑ γ, c p γ * action (m γ) f x‖ ^ 2 =
        ∑ ξ, ‖∑ γ, c p γ * m γ ξ‖ ^ 2 * ‖ft f ξ‖ ^ 2 := by
    simpa only [action_sum univ m (c p) f] using
      action_energy (fun ξ => ∑ γ, c p γ * m γ ξ) f
  rw [mass, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm,
    mul_sum, sum_congr rfl (fun p _ => he p), sum_comm]
  conv_rhs => rw [mul_sum]
  refine sum_le_sum fun ξ _ => ?_
  rw [← sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (sum_coeff_sq_le c (fun γ => m γ ξ) hB hc (hm ξ)) (sq_nonneg _)

theorem rowBound_of_multiplier (m : Γ → Vec N → ℂ) (f : Vec N → ℂ)
    (E : Finset (Vec N)) {B : ℝ} (hB : 0 ≤ B) (hm : ∀ ξ, ∑ γ, ‖m γ ξ‖ ≤ B) :
    RowBound E (fun x γ => action (m γ) f x) (16 * B * mass m f) := by
  intro u v _ _ a b t _
  let c (p : ZMod u × ZMod v) (γ : Γ) := C p.1 (a γ) * K p.2 (t : ZMod v) (b γ)
  have hc (γ : Γ) : ∑ p, ‖c p γ‖ ^ 2 ≤ 16 / ((u : ℝ) * v) ^ 2 := by
    rw [Fintype.sum_prod_type]
    exact row_coeff_energy (a γ) (b γ) t
  calc
    _ ≤ ∑ x ∈ E, ∑ p : ZMod u × ZMod v, ‖∑ γ, c p γ * action (m γ) f x‖ ^ 2 := by
      refine sum_le_sum fun x _ => ?_
      rw [Fintype.sum_prod_type]
      exact rowMax_sq_le a b (fun γ => action (m γ) f x) t
    _ ≤ ∑ p : ZMod u × ZMod v, ∑ x, ‖∑ γ, c p γ * action (m γ) f x‖ ^ 2 := by
      rw [sum_comm]
      exact sum_le_sum fun _ _ => sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
    _ ≤ _ := (action_rows_energy m f c hB hc hm).trans_eq (by ring)

variable {s R : ℕ} [NeZero s]

def orderMult (R : ℕ) (t : ℤ) (s : ℕ) [NeZero s] (N : ℕ) [NeZero N]
    (γ : Exact s) (ξ : Vec N) : ℂ :=
  W4 R t (frequency γ.val - frequency ξ)

def orderMass (R : ℕ) (t : ℤ) (s : ℕ) (f : Vec N → ℂ) : ℝ :=
  if hs : s = 0 then 0 else
    have : NeZero s := ⟨hs⟩
    mass (orderMult R t s N) f

theorem orderMass_eq (R : ℕ) (t : ℤ) (s : ℕ) [NeZero s] (f : Vec N → ℂ) :
    orderMass R t s f = mass (orderMult R t s N) f := by
  rw [orderMass, dite_eq_right (NeZero.ne s)]

theorem orderMass_nonneg (R : ℕ) (t : ℤ) (s : ℕ) (f : Vec N → ℂ) :
    0 ≤ orderMass R t s f := by
  by_cases hs : s = 0
  · rw [orderMass, dite_eq_left hs]
  have : NeZero s := ⟨hs⟩
  rw [orderMass_eq]
  exact mass_nonneg _ _

theorem values_rowBound (hR : 64 ≤ R) (t : ℤ) (s : ℕ) [NeZero s] (hs : s * time t ≤ R)
    (f : Vec N → ℂ) (E : Finset (Vec N)) :
    RowBound E (values s R t f) (16 * (16 * gridCost * gain t) * orderMass R t s f) := by
  rw [orderMass_eq]
  refine rowBound_of_multiplier (orderMult R t s N) f E
    (mul_nonneg (mul_nonneg (by norm_num) gridCost_pos.le) (gain_pos _).le) ?_
  intro ξ
  refine le_trans ?_ (sum_W4_separated hR t s hs (frequency ξ))
  have he := sum_le_univ_sum_of_nonneg
    (s := univ.image (fun γ : Exact s => γ.val))
    (f := fun b => ‖W4 R t (frequency b - frequency ξ)‖) (fun _ => norm_nonneg _)
  rw [sum_image Subtype.val_injective.injOn] at he
  exact he

end Odd4.Low
