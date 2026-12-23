module

public import Odd4.Low.Rows
public import Odd4.Jacobi.Divisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Two estimates for the sum of lifts

For an arbitrary finite subset of the odd lifting factors up to `D`, the
Möbius expansion gives a sum over pairs `(h,e)` satisfying `h*e ∈ I`.
We bound the sum over `e` by two. We can then either retain `h ∣ n` to
cancel the normalisation, or keep the separate bounds at `gcd h v`.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset Odd4.Finite

def rho (n : ℕ) : ℝ := ∑ h ∈ n.divisors, 1 / (h : ℝ)

theorem one_le_rho {n : ℕ} (hn : n ≠ 0) : 1 ≤ rho n := by
  simpa only [rho, Nat.cast_one, div_one] using
    single_le_sum (f := fun h : ℕ => 1 / (h : ℝ)) (fun _ _ => by positivity)
      (Nat.one_mem_divisors.mpr hn)

theorem mul_rho_eq_divisorSum (n : ℕ) :
    (n : ℝ) * rho n = (Odd4.Jacobi.divisorSum n : ℝ) := by
  have he : ∑ h ∈ n.divisors, ((n / h : ℕ) : ℝ) = ∑ h ∈ n.divisors, (h : ℝ) := by
    rw [← Nat.sum_divisorsAntidiagonal (fun _ e => (e : ℝ)),
      Nat.sum_divisorsAntidiagonal' (fun _ e => (e : ℝ))]
  rw [rho, mul_sum, Odd4.Jacobi.divisorSum, Nat.cast_sum, ← he]
  refine sum_congr rfl fun h hh => ?_
  have hh' : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hh).ne'
  rw [← mul_div_assoc, mul_one, div_eq_iff hh', ← Nat.cast_mul,
    Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hh)]

private theorem sum_inv_sq_le_aux (d : ℕ) :
    ∑ e ∈ Icc 1 (d + 1), 1 / (e : ℝ) ^ 2 ≤ 2 - 1 / ((d : ℝ) + 1) := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ d + 1 + 1)]
    refine (add_le_add_left ih _).trans ?_
    push_cast
    field_simp
    nlinarith

theorem sum_inv_sq_le (D : ℕ) : ∑ e ∈ Icc 1 D, 1 / (e : ℝ) ^ 2 ≤ 2 := by
  cases D with
  | zero => simp
  | succ d => exact (sum_inv_sq_le_aux d).trans (sub_le_self _ (by positivity))

/-- The total absolute weight of all pairs with a fixed first factor is
bounded by twice the weight of that factor. -/
theorem sum_antidiagonal_weight_le {n D : ℕ} {I : Finset ℕ} (hn : n ≠ 0)
    (hI : ∀ d ∈ I, d ≤ D) (M : ℕ → ℝ) (hM : ∀ h, 0 ≤ M h) :
    (∑ d ∈ I, ∑ p ∈ d.divisorsAntidiagonal,
      if p.1 ∣ n then M p.1 * (1 / (p.2 : ℝ) ^ 2) else 0) ≤
      2 * ∑ h ∈ n.divisors with h ≤ D, M h := by
  let S := (n.divisors.filter fun h => h ≤ D)
  have hdis : (I : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
    intro d _ d' _ hne
    refine disjoint_left.mpr ?_
    intro p hp hp'
    exact hne ((Nat.mem_divisorsAntidiagonal.mp hp).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hp').1)
  have hsub : ((I.biUnion Nat.divisorsAntidiagonal).filter fun p => p.1 ∣ n) ⊆
      S ×ˢ Icc 1 D := by
    intro p hp
    obtain ⟨hm, hpn⟩ := mem_filter.mp hp
    obtain ⟨d, hd, hpd⟩ := mem_biUnion.mp hm
    have hd0 := (Nat.mem_divisorsAntidiagonal.mp hpd).2
    have hle {x : ℕ} (hx : x ∈ d.divisors) : x ≤ D :=
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) (Nat.dvd_of_mem_divisors hx)).trans (hI d hd)
    have hp₁ := Nat.fst_mem_divisors_of_mem_antidiagonal hpd
    have hp₂ := Nat.snd_mem_divisors_of_mem_antidiagonal hpd
    exact mem_product.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hpn, hn⟩, hle hp₁⟩,
      mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hp₂, hle hp₂⟩⟩
  rw [← sum_biUnion hdis, ← sum_filter]
  calc
    _ ≤ ∑ p ∈ S ×ˢ Icc 1 D, M p.1 * (1 / (p.2 : ℝ) ^ 2) :=
      sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => mul_nonneg (hM p.1) (by positivity)
    _ = (∑ h ∈ S, M h) * ∑ e ∈ Icc 1 D, 1 / (e : ℝ) ^ 2 := by
      rw [sum_product, sum_mul_sum]
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (sum_inv_sq_le D) (sum_nonneg fun h _ => hM h)

variable {Γ : Type*} [Fintype Γ] {u v n D : ℕ} [NeZero u] [NeZero v] {I : Finset ℕ}

theorem sum_liftRow_le (a : Γ → Vec u) (b : Γ → Vec v) (z : Γ → ℂ)
    (hn : n ≠ 0) (hv : Odd v)
    (hI : ∀ d ∈ I, Odd d ∧ d ≤ D ∧ u.Coprime (v * d))
    (M : ℕ → ℝ) (hM : ∀ t, 0 ≤ M t)
    (hrow : ∀ (x : ZMod u) (r : ZMod v) (t : ℕ), t ∣ v → ‖row a b z x r t‖ ≤ M t) :
    ‖∑ d ∈ I, liftRow a b z n d‖ ≤
      2 * ∑ h ∈ n.divisors with h ≤ D, M (h.gcd v) / (h : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (sum_le_sum fun d hd =>
    liftRow_norm_le a b z n hv (hI d hd).1 (hI d hd).2.2 M hM hrow) ?_
  exact sum_antidiagonal_weight_le hn (fun d hd => (hI d hd).2.1)
    (fun h => M (h.gcd v) / (h : ℝ)) (fun _ => div_nonneg (hM _) (Nat.cast_nonneg _))

/-- Normalising by `rho n` allows a bound independent of `D` and `I`. -/
theorem coeff_uniform (a : Γ → Vec u) (b : Γ → Vec v) (z : Γ → ℂ)
    (hn : n ≠ 0) (hv : Odd v)
    (hI : ∀ d ∈ I, Odd d ∧ d ≤ D ∧ u.Coprime (v * d))
    (M : ℝ) (hM : 0 ≤ M)
    (hrow : ∀ (x : ZMod u) (r : ZMod v) (t : ℕ), t ∣ v → ‖row a b z x r t‖ ≤ M) :
    ‖∑ d ∈ I, liftRow a b z n d‖ / rho n ≤ 2 * M := by
  have hρ : 0 < rho n := lt_of_lt_of_le zero_lt_one (one_le_rho hn)
  rw [div_le_iff₀ hρ]
  refine (sum_liftRow_le a b z hn hv hI (fun _ => M) (fun _ => hM) hrow).trans ?_
  rw [mul_assoc, rho]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 2)
  rw [mul_sum]
  simp only [← mul_div_assoc, mul_one]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => div_nonneg hM (Nat.cast_nonneg _))

/-- Alternatively, maximise in the two residue variables for each divisor
separately, and pay a harmonic weight. -/
theorem coeff_harmonic (a : Γ → Vec u) (b : Γ → Vec v) (z : Γ → ℂ)
    (hn : n ≠ 0) (hv : Odd v)
    (hI : ∀ d ∈ I, Odd d ∧ d ≤ D ∧ u.Coprime (v * d))
    (M : ℕ → ℝ) (hM : ∀ t, 0 ≤ M t)
    (hrow : ∀ (x : ZMod u) (r : ZMod v) (t : ℕ), t ∣ v → ‖row a b z x r t‖ ≤ M t) :
    ‖∑ d ∈ I, liftRow a b z n d‖ / rho n ≤
      2 * ∑ h ∈ Icc 1 D, M (h.gcd v) / (h : ℝ) := by
  refine (div_le_self (norm_nonneg _) (one_le_rho hn)).trans ?_
  refine (sum_liftRow_le a b z hn hv hI M hM hrow).trans ?_
  refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ ?_) (by norm_num)
  · intro h hh
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hh).1, (mem_filter.mp hh).2⟩
  · exact fun _ _ _ => div_nonneg (hM _) (Nat.cast_nonneg _)

theorem two_pow_lifts_coprime (k : ℕ) {v d : ℕ} (hv : Odd v) (hd : Odd d) :
    (2 ^ k).Coprime (v * d) :=
  (Nat.coprime_two_left.mpr (hv.mul hd)).pow_left k

end Odd4.Low
