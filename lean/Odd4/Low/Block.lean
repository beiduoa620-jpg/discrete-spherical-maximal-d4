module

public import Odd4.Low.FourthRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# One dyadic interval of orders

The first term of `bandFactor` uses the divisor estimate, the second the
harmonic estimate. Both follow from a single application of Cauchy–Schwarz
in the order variable and the estimate for `orderMass`.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset Odd4.Finite

def bandFactor (S D : ℕ) (L : ℝ) : ℝ :=
  1 / root4 S + root4 S / root4 D * Real.sqrt (D / L)

theorem bandFactor_nonneg (S D : ℕ) (L : ℝ) : 0 ≤ bandFactor S D L :=
  add_nonneg (div_nonneg zero_le_one (root4_nonneg _))
    (mul_nonneg (div_nonneg (root4_nonneg _) (root4_nonneg _)) (Real.sqrt_nonneg _))

private theorem band_arithmetic {S D : ℕ} {L : ℝ} (hS : 0 < S) (hD : 0 < D) (hL : 0 < L) :
    (S : ℝ) * bandWeight S D ^ 2 * (1 + 556875 * (S : ℝ) ^ 2 / L) ≤
      (4000 * divisorCost * bandFactor S D L) ^ 2 := by
  let m := min (root4 S) (root4 D / root4 S)
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have ha := root4_pos hs
  have hb := root4_pos hd
  have hm : 0 ≤ m := le_min ha.le (by positivity)
  have h₁ : m ^ 2 / S ≤ (1 / root4 S) ^ 2 := by
    refine (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hm (min_le_left _ _) 2) hs.le).trans_eq ?_
    field_simp
    rw [root4_four hs.le]
  have h₂ : m ^ 2 * S / L ≤ (root4 S / root4 D * Real.sqrt (D / L)) ^ 2 := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hm (min_le_right _ _) 2) hs.le) hL.le).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    rw [root4_four hs.le, root4_four hd.le, mul_comm]
  have hb₁ := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / root4 S)
    (show 1 / root4 S ≤ bandFactor S D L from le_add_of_nonneg_right (by positivity)) 2
  have hb₂ := pow_le_pow_left₀ (by positivity : 0 ≤ root4 S / root4 D * Real.sqrt (D / L))
    (show root4 S / root4 D * Real.sqrt (D / L) ≤ bandFactor S D L from
      le_add_of_nonneg_left (by positivity)) 2
  calc
    _ = (4 * divisorCost) ^ 2 * (m ^ 2 / S + 556875 * (m ^ 2 * S / L)) := by
      change (S : ℝ) * (4 * divisorCost * m / S) ^ 2 * _ = _
      field_simp
    _ ≤ (4 * divisorCost) ^ 2 * (1000000 * bandFactor S D L ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      linarith [h₁.trans hb₁, h₂.trans hb₂, sq_nonneg (bandFactor S D L)]
    _ = _ := by ring

variable {N R S D s : ℕ} [NeZero N] {E : Finset (Vec N)}
  {n : Vec N → ℕ} {c : Vec N → ℂ}

theorem orderOn_energy (hR : 64 ≤ R) (t : ℤ) (hT : D * time t ≤ R)
    (hS : 0 < S) (hs : S ≤ s) (hs' : s < 2 * S) (hsD : s ≤ D)
    (hn : ∀ x ∈ E, n x ≠ 0) (hc : ∀ x ∈ E, ‖c x‖ ≤ 1 / rho (n x))
    (f : Vec N → ℂ) :
    ∑ x ∈ E, ‖c x * orderOn s R D t (n x) f x‖ ^ 2 ≤
      bandWeight S D ^ 2 * (16 * (16 * gridCost * gain t) * orderMass R t s f) := by
  have hsp := hS.trans_le hs
  have : NeZero s := ⟨hsp.ne'⟩
  obtain ⟨j, v, hv, hsv⟩ := Nat.exists_eq_two_pow_mul_odd hsp.ne'
  have hv' : 0 < v := by obtain ⟨m, hm⟩ := hv; omega
  have : NeZero v := ⟨hv'.ne'⟩
  have hvs : v ≤ s := by rw [hsv]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hsT : (s : ℝ) * time t ≤ R :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsD) (time_pos _).le).trans hT
  have hK : 0 ≤ 16 * (16 * gridCost * gain t) * orderMass R t s f :=
    mul_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg (by norm_num) gridCost_pos.le) (gain_pos _).le))
      (orderMass_nonneg _ _ _ _)
  simp only [orderOn_eq]
  refine (order_energy j hv hsv (values s R t f) hn hc (M := D) (D := fun _ => D)
    (fun _ _ => le_rfl) hK (values_rowBound hR t s hsT f E)).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (div_nonneg (mul_nonneg (by norm_num) (le_min (Real.sqrt_nonneg _)
      (harmonicMass_nonneg _))) (Nat.cast_nonneg _))
    (order_weight_le hv' hvs hS hs hs') 2) hK

def blockCost : ℝ := 4000 * divisorCost * Real.sqrt (512 * gridCost * multCost)
theorem blockCost_pos : 0 < blockCost := by
  have := divisorCost_pos
  have := gridCost_pos
  have := multCost_pos
  unfold blockCost
  positivity

theorem block_energy (hR : 64 ≤ R) (t : ℤ) (hT : D * time t ≤ R)
    (hS : 0 < S) (hSD : S ≤ D) {I : Finset ℕ}
    (hI : ∀ s ∈ I, S ≤ s ∧ s < 2 * S ∧ s ≤ D)
    (hn : ∀ x ∈ E, n x ≠ 0) (hc : ∀ x ∈ E, ‖c x‖ ≤ 1 / rho (n x))
    (f : Vec N → ℂ) :
    ∑ x ∈ E, ‖∑ s ∈ I, c x * orderOn s R D t (n x) f x‖ ^ 2 ≤
      (blockCost * gain t * bandFactor S D (R / time t)) ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  have hsub : I ⊆ Ico S (2 * S) := fun s hs =>
    mem_Ico.mpr ⟨(hI s hs).1, (hI s hs).2.1⟩
  have hcard : (I.card : ℝ) ≤ S := by
    have h := card_le_card hsub
    rw [Nat.card_Ico, show 2 * S - S = S by omega] at h
    exact_mod_cast h
  have hE : 0 ≤ ∑ x, ‖f x‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hST : (S : ℝ) * time t ≤ R :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hSD) (time_pos _).le).trans hT
  have hL : 0 < R / time t := div_pos
    (by exact_mod_cast (show 0 < R by omega)) (time_pos t)
  have hg := gain_pos t
  have hG := gridCost_pos
  have hM := multCost_pos
  let V (s : ℕ) (x : Vec N) := c x * orderOn s R D t (n x) f x
  calc
    _ ≤ ∑ x ∈ E, (I.card : ℝ) * ∑ s ∈ I, ‖V s x‖ ^ 2 := by
      refine sum_le_sum fun x _ => ?_
      simpa only [sum_const, nsmul_eq_mul, mul_one] using
        Large.weighted_point I (fun _ => 1) (fun s => V s x) (fun s => ‖V s x‖ ^ 2)
          (fun _ _ => zero_le_one) (fun _ _ => by rw [one_mul]) (fun _ _ => sq_nonneg _)
    _ ≤ (S : ℝ) * (bandWeight S D ^ 2 * (16 * (16 * gridCost * gain t) *
          ∑ s ∈ I, orderMass R t s f)) := by
      rw [← mul_sum, sum_comm (s := E)]
      refine mul_le_mul hcard ?_ (sum_nonneg fun _ _ =>
        sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
      simp only [mul_sum]
      exact sum_le_sum fun s hs => orderOn_energy hR t hT hS
        (hI s hs).1 (hI s hs).2.1 (hI s hs).2.2 hn hc f
    _ ≤ (S : ℝ) * (bandWeight S D ^ 2 * (16 * (16 * gridCost * gain t) *
        (2 * (1 + 556875 * (S : ℝ) ^ 2 / (R / time t)) * (multCost * gain t) *
          ∑ x, ‖f x‖ ^ 2))) := by
      gcongr
      exact orderMass_band (fun s hs => ⟨(hI s hs).1, (hI s hs).2.1⟩) hS hR t hST f
    _ = ((S : ℝ) * bandWeight S D ^ 2 * (1 + 556875 * (S : ℝ) ^ 2 / (R / time t))) *
        ((512 * gridCost * multCost) * gain t ^ 2 * ∑ x, ‖f x‖ ^ 2) := by ring
    _ ≤ (4000 * divisorCost * bandFactor S D (R / time t)) ^ 2 *
        ((512 * gridCost * multCost) * gain t ^ 2 * ∑ x, ‖f x‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (band_arithmetic hS (hS.trans_le hSD) hL) (by positivity)
    _ = _ := by
      unfold blockCost
      rw [mul_pow (_ * gain t), mul_pow _ (gain t), mul_pow _ (Real.sqrt _),
        Real.sq_sqrt (by positivity)]
      ring

end Odd4.Low
