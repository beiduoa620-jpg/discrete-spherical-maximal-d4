module

public import Odd4.Low.Grid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Fourier analysis on a finite quotient of the lattice

The period `N` will only need to separate finitely many lattice points.
It need not be divisible by any rational frequency denominator. The input
and output carry counting measure and the frequency side carries the factor
`N⁻⁴` in the inverse Fourier transform.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset Odd4.Finite ZMod

def reduce (q : ℕ) (v : Point) : Vec q := fun i => (v i : ZMod q)

theorem reduce_sub (q : ℕ) (x y : Point) :
    reduce q (x - y) = reduce q x - reduce q y := by
  funext i
  simp only [reduce, Pi.sub_apply, Int.cast_sub]

theorem reduce_Q (q : ℕ) (v : Point) : (Q v : ZMod q) = quad (reduce q v) := by
  simp only [Q, quad, reduce, Int.cast_sum, Int.cast_pow]

theorem pairPhase_add (ξ η : RealVec) (v : Point) :
    pairPhase (ξ + η) v = pairPhase ξ v * pairPhase η v := by
  simp only [pairPhase, Pi.add_apply, add_mul, sum_add_distrib, osc_add]

theorem pairPhase_frequency {q : ℕ} [NeZero q] (b : Vec q) (v : Point) :
    pairPhase (frequency b) v = stdAddChar (dotProduct b (reduce q v)) := by
  rw [pairPhase, ← prod_osc, dotProduct, std_sum]
  refine Fintype.prod_congr _ _ fun i => ?_
  have he := osc_std_int (q := q) (((b i).val : ℤ) * v i)
  rw [Int.cast_mul, Int.cast_natCast, Int.cast_mul, Int.cast_natCast, natCast_zmod_val] at he
  rw [frequency, div_mul_eq_mul_div]
  exact he

theorem pairPhase_sub {N : ℕ} [NeZero N] (η : RealVec) (ξ : Vec N) (v : Point) :
    pairPhase (η - frequency ξ) v =
      pairPhase η v * stdAddChar (-dotProduct ξ (reduce N v)) := by
  rw [sub_eq_add_neg, pairPhase_add]
  congr 1
  rw [AddChar.map_neg_eq_conj, ← pairPhase_frequency]
  simp only [pairPhase, Pi.neg_apply, neg_mul, sum_neg_distrib, osc_neg]

variable {N : ℕ} [NeZero N]

def ft (f : Vec N → ℂ) (ξ : Vec N) : ℂ :=
  ∑ x, stdAddChar (-dotProduct ξ x) * f x

def ift (g : Vec N → ℂ) (x : Vec N) : ℂ :=
  ((N : ℂ) ^ 4)⁻¹ * ∑ ξ, stdAddChar (dotProduct ξ x) * g ξ

theorem ft_ift (g : Vec N → ℂ) : ft (ift g) = g := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  funext ξ
  simp only [ft, ift, mul_left_comm _ (((N : ℂ) ^ 4)⁻¹)]
  rw [← mul_sum]
  conv_lhs =>
    arg 2
    simp only [mul_sum]
    rw [sum_comm]
  have hinner (η : Vec N) :
      ∑ x, stdAddChar (-dotProduct ξ x) * (stdAddChar (dotProduct η x) * g η) =
        (if η = ξ then (N : ℂ) ^ 4 else 0) * g η := by
    have he := sum_char_dot (η - ξ)
    simp only [sub_eq_zero] at he
    rw [← he, sum_mul]
    refine Fintype.sum_congr _ _ fun x => ?_
    rw [← mul_assoc, ← AddChar.map_add_eq_mul, sub_dotProduct, neg_add_eq_sub]
  simp only [hinner, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  field_simp

theorem ift_ft (f : Vec N → ℂ) : ift (ft f) = f := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  funext x
  unfold ift ft
  conv_lhs =>
    arg 2
    simp only [mul_sum]
    rw [sum_comm]
  have hinner (y : Vec N) :
      ∑ ξ, stdAddChar (dotProduct ξ x) * (stdAddChar (-dotProduct ξ y) * f y) =
        (if x = y then (N : ℂ) ^ 4 else 0) * f y := by
    have he := sum_char_dot (x - y)
    simp only [sub_eq_zero] at he
    rw [← he, sum_mul]
    refine Fintype.sum_congr _ _ fun ξ => ?_
    rw [← mul_assoc, ← AddChar.map_add_eq_mul, dotProduct_comm (x - y),
      dotProduct_sub, sub_eq_add_neg]
  simp only [hinner, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  field_simp

theorem ft_injective : Function.Injective (ft (N := N)) :=
  Function.LeftInverse.injective ift_ft

theorem ft_energy (f : Vec N → ℂ) :
    (∑ ξ, ‖ft f ξ‖ ^ 2) = (N : ℝ) ^ 4 * ∑ x, ‖f x‖ ^ 2 := by
  have he (ξ : Vec N) : ft f ξ = dft4 f (-ξ) := by
    simp only [ft, dft4, dotProduct_neg, dotProduct_comm ξ]
  simp only [he]
  rw [← dft4_energy f]
  exact Equiv.sum_comp (Equiv.neg (Vec N)) (fun ξ => ‖dft4 f ξ‖ ^ 2)

def action (m f : Vec N → ℂ) : Vec N → ℂ :=
  ift (fun ξ => m ξ * ft f ξ)

theorem ft_action (m f : Vec N → ℂ) (ξ : Vec N) :
    ft (action m f) ξ = m ξ * ft f ξ := congrFun (ft_ift _) ξ

theorem action_energy (m f : Vec N → ℂ) :
    (N : ℝ) ^ 4 * ∑ x, ‖action m f x‖ ^ 2 =
      ∑ ξ, ‖m ξ‖ ^ 2 * ‖ft f ξ‖ ^ 2 := by
  rw [← ft_energy]
  simp only [ft_action, norm_mul, mul_pow]

theorem action_energy_le (m f : Vec N → ℂ) {A : ℝ} (hm : ∀ ξ, ‖m ξ‖ ≤ A) :
    ∑ x, ‖action m f x‖ ^ 2 ≤ A ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  apply (mul_le_mul_iff_right₀ (pow_pos hN 4)).mp
  rw [action_energy, mul_left_comm _ (A ^ 2), ← ft_energy, mul_sum]
  exact sum_le_sum fun ξ _ =>
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hm ξ) 2) (sq_nonneg _)

theorem action_comp (m m' f : Vec N → ℂ) :
    action m (action m' f) = action (fun ξ => m ξ * m' ξ) f := by
  apply ft_injective
  funext ξ
  rw [ft_action, ft_action, ft_action, mul_assoc]

theorem action_sum {ι : Type*} (s : Finset ι) (m : ι → Vec N → ℂ)
    (c : ι → ℂ) (f : Vec N → ℂ) (x : Vec N) :
    action (fun ξ => ∑ i ∈ s, c i * m i ξ) f x = ∑ i ∈ s, c i * action (m i) f x := by
  unfold action ift
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  refine Fintype.sum_congr _ _ fun ξ => ?_
  ring

theorem action_sum_input {ι : Type*} (s : Finset ι) (m : Vec N → ℂ)
    (c : ι → ℂ) (f : ι → Vec N → ℂ) (x : Vec N) :
    action m (fun y => ∑ i ∈ s, c i * f i y) x = ∑ i ∈ s, c i * action m (f i) x := by
  have he (ξ : Vec N) :
      ft (fun y => ∑ i ∈ s, c i * f i y) ξ = ∑ i ∈ s, c i * ft (f i) ξ := by
    simp only [ft, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    refine Fintype.sum_congr _ _ fun y => ?_
    ring
  simp only [action, ift, he, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  refine Fintype.sum_congr _ _ fun ξ => ?_
  ring

theorem action_sub (m m' f : Vec N → ℂ) (x : Vec N) :
    action (fun ξ => m ξ - m' ξ) f x = action m f x - action m' f x := by
  simp only [action, ift, sub_mul, mul_sub, sum_sub_distrib]

def convolve (N : ℕ) (s : Finset Point) (K : Point → ℂ) (f : Vec N → ℂ) (x : Vec N) : ℂ :=
  ∑ v ∈ s, K v * f (x - reduce N v)

def symbol (N : ℕ) [NeZero N] (s : Finset Point) (K : Point → ℂ) (ξ : Vec N) : ℂ :=
  ∑ v ∈ s, K v * stdAddChar (-dotProduct ξ (reduce N v))

theorem action_symbol (s : Finset Point) (K : Point → ℂ) (f : Vec N → ℂ) :
    action (symbol N s K) f = convolve N s K f := by
  apply ft_injective
  funext ξ
  rw [ft_action, symbol, sum_mul]
  conv_rhs =>
    unfold ft convolve
    simp only [mul_sum]
    rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [ft, mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (reduce N v)) _ _ fun x => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, dotProduct_add, neg_add,
    AddChar.map_add_eq_mul]
  ring

end Odd4.Low
