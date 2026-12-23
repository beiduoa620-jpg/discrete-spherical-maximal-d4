module

public import Odd4.Finite.Gauss
public import Odd4.Finite.Kloosterman
public import Odd4.Finite.Slices
public import Mathlib.Data.Nat.GCD.BigOperators

/-!
# The operator at a constant squared radius

An elementary fourth moment gives squared norm at most √(3/p) at every odd
prime p not dividing the radius parameter.  The Chinese remainder identity
then multiplies those savings over any coprime product of good primes.
-/

@[expose] public section

noncomputable section

namespace Odd4.Finite

open Finset ZMod

section Prime

variable {p : ℕ} [Fact p.Prime]

theorem dft4_chirp (hp : 2 < p) (a : (ZMod p)ˣ) (F : Vec p → ℂ) (ξ : Vec p) :
    dft4 (chirp a F) ξ =
      (stdAddChar (-quad ξ / (4 * (a : ZMod p))) * (p : ℂ) ^ 2) * dft4 F ξ := by
  rw [← gauss4_freq hp a a.ne_zero]
  unfold dft4 chirp
  simp only [mul_sum]
  rw [sum_comm]
  refine Fintype.sum_congr _ _ fun y ↦ ?_
  rw [sum_mul]
  refine Fintype.sum_equiv (Equiv.addRight y).symm _ _ fun x ↦ ?_
  rw [show (Equiv.addRight y).symm x = x - y from (sub_eq_add_neg x y).symm]
  change stdAddChar (dotProduct x ξ) * (stdAddChar ((a : ZMod p) * quad (x - y)) * F y) =
    stdAddChar (dotProduct (x - y) ξ) * stdAddChar ((a : ZMod p) * quad (x - y)) *
      (stdAddChar (dotProduct y ξ) * F y)
  rw [mul_right_comm (stdAddChar _) (stdAddChar _) (stdAddChar _ * _),
    ← mul_assoc (stdAddChar (dotProduct (x - y) ξ)), ← AddChar.map_add_eq_mul,
    sub_dotProduct, sub_add_cancel]
  ring

/-- Fourier multiplier from Section 14. -/
theorem dft4_V_fixed (hp : 2 < p) (F : Vec p → ℂ) (r : ZMod p) (ξ : Vec p) :
    dft4 (fun x ↦ V F x r) ξ =
      ((p : ℂ)⁻¹ * klo (-r) (-quad ξ / 4)) * dft4 F ξ := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have he : dft4 (fun x ↦ V F x r) ξ =
      ((p : ℂ) ^ 3)⁻¹ * ∑ a : (ZMod p)ˣ,
        stdAddChar (r * (-(a : ZMod p))) * dft4 (chirp a F) ξ := by
    simp only [dft4, V_eq, mul_sum]
    rw [sum_comm]
    refine Fintype.sum_congr _ _ fun a ↦ Fintype.sum_congr _ _ fun x ↦ ?_
    ring
  rw [he, klo, mul_sum, mul_sum, sum_mul]
  refine Fintype.sum_congr _ _ fun a ↦ ?_
  rw [dft4_chirp hp, AddChar.map_add_eq_mul, div_div, neg_mul, mul_neg]
  field_simp

theorem multiplier_sq_le (r t : ZMod p) (hr : r ≠ 0) :
    ‖(p : ℂ)⁻¹ * klo r t‖ ^ 2 ≤ Real.sqrt (3 / (p : ℝ)) := by
  have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  apply Real.le_sqrt_of_sq_le
  rw [norm_mul, norm_inv, Complex.norm_natCast, ← pow_mul, show 2 * 2 = 4 by rfl, mul_pow]
  have h := mul_le_mul_of_nonneg_left (klo_bound r t hr) (show 0 ≤ (p : ℝ)⁻¹ ^ 4 by positivity)
  refine h.trans_eq ?_
  field_simp

theorem V_fixed_prime (hp : 2 < p) (r : ZMod p) (hr : r ≠ 0) (F : Vec p → ℂ) :
    (∑ x, ‖V F x r‖ ^ 2) ≤ Real.sqrt (3 / (p : ℝ)) * ∑ y, ‖F y‖ ^ 2 := by
  apply le_of_mul_le_mul_left _ (show 0 < (p : ℝ) ^ 4 from pow_pos
    (Nat.cast_pos.mpr (NeZero.pos _)) _)
  rw [← dft4_energy (fun x ↦ V F x r), mul_left_comm ((p : ℝ) ^ 4), ← dft4_energy, mul_sum]
  refine sum_le_sum fun ξ _ ↦ ?_
  rw [dft4_V_fixed hp, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (multiplier_sq_le _ _ (neg_ne_zero.mpr hr)) (sq_nonneg _)

end Prime

section Composite

variable {d L : ℕ} [NeZero d] [NeZero L]

/-- Multiplication of the squared operator norm bounds for two coprime factors. -/
theorem V_fixed_crt (h : d.Coprime L) (r : ZMod (d * L)) {A B : ℝ}
    (hA : 0 ≤ A)
    (hd : ∀ F : Vec d → ℂ, (∑ x, ‖V F x (ZMod.cast r)‖ ^ 2) ≤ A * ∑ y, ‖F y‖ ^ 2)
    (hL : ∀ F : Vec L → ℂ, (∑ x, ‖V F x (ZMod.cast r)‖ ^ 2) ≤ B * ∑ y, ‖F y‖ ^ 2)
    (F : Vec (d * L) → ℂ) :
    (∑ x, ‖V F x r‖ ^ 2) ≤ A * B * ∑ y, ‖F y‖ ^ 2 := by
  rw [← Equiv.sum_comp (crtVec h).symm, Fintype.sum_prod_type_right, ← splitInput_energy h F]
  simp only [V_crt h, red_crtVec_left, red_crtVec_right]
  refine (sum_le_sum fun v _ ↦ hd (fun u ↦ V (splitInput h F u) v (ZMod.cast r))).trans ?_
  rw [← mul_sum, sum_comm, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hA
  rw [mul_sum]
  exact sum_le_sum fun u _ ↦ hL (splitInput h F u)

end Composite

/-- A fixed-radius estimate with one factor √(3/p) per good prime in squared norm.
The cofactor L may be arbitrary, including one. -/
theorem V_fixed_product {q L : ℕ} [NeZero q] (S : Finset ℕ) (n : ℤ)
    (hq : q = (∏ p ∈ S, p) * L)
    (hS : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ p.Coprime L ∧ (n : ZMod p) ≠ 0)
    (F : Vec q → ℂ) :
    (∑ x, ‖V F x (n : ZMod q)‖ ^ 2) ≤
      (∏ p ∈ S, Real.sqrt (3 / (p : ℝ))) * (16 * ∑ y, ‖F y‖ ^ 2) := by
  induction S using Finset.induction_on generalizing q with
  | empty =>
    rw [prod_empty, one_mul]
    exact V_select univ (fun _ ↦ (n : ZMod q)) F
  | @insert p S hp ih =>
    obtain ⟨hpp, hp2, hpL, hn⟩ := hS p (mem_insert_self _ _)
    have he (r : ℕ) (hr : r ∈ S) := hS r (mem_insert_of_mem hr)
    have hprod : p.Coprime (∏ r ∈ S, r) :=
      Nat.coprime_prod_right_iff.mpr fun r hr ↦
        (Nat.coprime_primes hpp (he r hr).1).mpr (fun e ↦ hp (e.symm ▸ hr))
    have h := hprod.mul_right hpL
    rw [prod_insert hp, mul_assoc] at hq
    subst q
    let : Fact p.Prime := ⟨hpp⟩
    let : NeZero ((∏ r ∈ S, r) * L) :=
      ⟨right_ne_zero_of_mul (NeZero.ne (p * ((∏ r ∈ S, r) * L)))⟩
    rw [prod_insert hp, mul_assoc, ← mul_assoc (∏ r ∈ S, Real.sqrt (3 / (r : ℝ))),
      ← mul_assoc (Real.sqrt (3 / (p : ℝ)))]
    refine V_fixed_crt h _ (Real.sqrt_nonneg _) ?_ ?_ F
    · intro G
      rw [ZMod.cast_intCast (dvd_mul_right p _)]
      exact V_fixed_prime hp2 n hn G
    · intro G
      rw [ZMod.cast_intCast (dvd_mul_left _ p), mul_assoc]
      exact ih rfl he G

/-- The dependence on the product d and the number of good primes is explicit. -/
theorem V_fixed_composite {q d L : ℕ} [NeZero q] (S : Finset ℕ) (n : ℤ)
    (hd : d = ∏ p ∈ S, p) (hq : q = d * L)
    (hS : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ p.Coprime L ∧ (n : ZMod p) ≠ 0)
    (F : Vec q → ℂ) :
    (∑ x, ‖V F x (n : ZMod q)‖ ^ 2) ≤
      Real.sqrt (3 ^ S.card / (d : ℝ)) * (16 * ∑ y, ‖F y‖ ^ 2) := by
  subst d
  have h := V_fixed_product S n hq hS F
  rw [← Real.sqrt_prod S (x := fun p ↦ 3 / (p : ℝ)) (fun _ _ ↦ by positivity),
    prod_div_distrib, prod_const, ← Nat.cast_prod] at h
  exact h

end Odd4.Finite
