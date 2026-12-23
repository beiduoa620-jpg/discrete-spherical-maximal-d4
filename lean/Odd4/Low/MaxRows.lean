module

public import Odd4.Low.OddSplit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Maxima of finite rows

The residue variables are finite. At fixed divisor we bound the square of
their maximum by the sum of the squares. In the uniform estimate we also
maximise over all divisors. The harmonic estimate keeps the divisors
separate until after the norm has been taken.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset Odd4.Finite

variable {X Γ : Type*} [Fintype Γ] {u v : ℕ} [NeZero u] [NeZero v]

def rowMax (a : Γ → Vec u) (b : Γ → Vec v) (z : Γ → ℂ) (t : ℕ) : ℝ :=
  univ.sup' univ_nonempty (fun p : ZMod u × ZMod v => ‖row a b z p.1 p.2 t‖)

theorem le_rowMax (a : Γ → Vec u) (b : Γ → Vec v) (z : Γ → ℂ)
    (x : ZMod u) (r : ZMod v) (t : ℕ) : ‖row a b z x r t‖ ≤ rowMax a b z t :=
  le_sup' (fun p : ZMod u × ZMod v => ‖row a b z p.1 p.2 t‖) (mem_univ (x, r))

theorem rowMax_nonneg (a : Γ → Vec u) (b : Γ → Vec v) (z : Γ → ℂ)
    (t : ℕ) : 0 ≤ rowMax a b z t := (norm_nonneg _).trans (le_rowMax a b z 0 0 t)

theorem rowMax_sq_le (a : Γ → Vec u) (b : Γ → Vec v) (z : Γ → ℂ) (t : ℕ) :
    rowMax a b z t ^ 2 ≤ ∑ x : ZMod u, ∑ r : ZMod v, ‖row a b z x r t‖ ^ 2 := by
  obtain ⟨p, hp, he⟩ := exists_mem_eq_sup' univ_nonempty
    (fun p : ZMod u × ZMod v => ‖row a b z p.1 p.2 t‖)
  rw [rowMax, he, ← Fintype.sum_prod_type' (fun x r => ‖row a b z x r t‖ ^ 2)]
  exact single_le_sum (f := fun p : ZMod u × ZMod v => ‖row a b z p.1 p.2 t‖ ^ 2)
    (fun _ _ => sq_nonneg _) hp

def rowAll (a : Γ → Vec u) (b : Γ → Vec v) (z : Γ → ℂ) : ℝ :=
  v.divisors.sup' ⟨1, Nat.one_mem_divisors.mpr (NeZero.ne v)⟩ (rowMax a b z)

theorem le_rowAll (a : Γ → Vec u) (b : Γ → Vec v) (z : Γ → ℂ)
    (x : ZMod u) (r : ZMod v) (t : ℕ) (ht : t ∣ v) : ‖row a b z x r t‖ ≤ rowAll a b z :=
  (le_rowMax a b z x r t).trans (le_sup' (rowMax a b z)
    (Nat.mem_divisors.mpr ⟨ht, NeZero.ne v⟩))

theorem rowAll_nonneg (a : Γ → Vec u) (b : Γ → Vec v) (z : Γ → ℂ) :
    0 ≤ rowAll a b z := (norm_nonneg _).trans (le_rowAll a b z 0 0 1 (one_dvd _))

theorem rowAll_energy (a : Γ → Vec u) (b : Γ → Vec v) (z : X → Γ → ℂ)
    (E : Finset X) {K : ℝ}
    (h : ∀ t : ℕ, t ∣ v → ∑ x ∈ E, rowMax a b (z x) t ^ 2 ≤ K) :
    ∑ x ∈ E, rowAll a b (z x) ^ 2 ≤ v.divisors.card * K := by
  calc
    _ ≤ ∑ x ∈ E, ∑ t ∈ v.divisors, rowMax a b (z x) t ^ 2 := by
      refine sum_le_sum fun x _ => ?_
      obtain ⟨t, ht, he⟩ := exists_mem_eq_sup'
        (show v.divisors.Nonempty from ⟨1, Nat.one_mem_divisors.mpr (NeZero.ne v)⟩)
        (rowMax a b (z x))
      rw [rowAll, he]
      exact single_le_sum (f := fun i => rowMax a b (z x) i ^ 2) (fun _ _ => sq_nonneg _) ht
    _ ≤ _ := by
      rw [sum_comm]
      refine (sum_le_sum (fun t ht => h t (Nat.dvd_of_mem_divisors ht))).trans_eq ?_
      rw [sum_const, nsmul_eq_mul]

/-- A real majorant can be summed before taking the square of the norm. -/
theorem weighted_majorant {ι : Type*} (E : Finset X) (I : Finset ι) (f : X → ℂ)
    (w : ι → ℝ) (g : ι → X → ℝ) {K : ℝ} (hw : ∀ i ∈ I, 0 ≤ w i)
    (hpoint : ∀ x ∈ E, ‖f x‖ ≤ ∑ i ∈ I, w i * g i x)
    (hg : ∀ i ∈ I, ∑ x ∈ E, g i x ^ 2 ≤ K) :
    ∑ x ∈ E, ‖f x‖ ^ 2 ≤ (∑ i ∈ I, w i) ^ 2 * K := by
  have hnon := sum_nonneg hw
  calc
    _ ≤ ∑ x ∈ E, (∑ i ∈ I, w i) * ∑ i ∈ I, w i * g i x ^ 2 := by
      refine sum_le_sum fun x hx => ?_
      refine (pow_le_pow_left₀ (norm_nonneg _) (hpoint x hx) 2).trans ?_
      exact sum_sq_le_sum_mul_sum_of_sq_le_mul I hw
        (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
        (fun i _ => by rw [mul_pow, sq (w i), mul_assoc])
    _ ≤ _ := by
      rw [← mul_sum, sum_comm (s := E), sq, mul_assoc, sum_mul I w K]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) hnon
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hg i hi) (hw i hi)

def harmonicMass (D : ℕ) : ℝ := ∑ h ∈ Icc 1 D, 1 / (h : ℝ)
theorem harmonicMass_nonneg (D : ℕ) : 0 ≤ harmonicMass D :=
  sum_nonneg fun _ _ => by positivity

variable {M : ℕ} {E : Finset X} {n : X → ℕ} {D : X → ℕ} {c : X → ℂ}

theorem lift_uniform_energy (hv : Odd v)
    (a : Γ → Vec u) (b : Γ → Vec v) (z : X → Γ → ℂ)
    (I : X → Finset ℕ)
    (hI : ∀ x ∈ E, ∀ d ∈ I x, Odd d ∧ d ≤ M ∧ u.Coprime (v * d))
    (hn : ∀ x ∈ E, n x ≠ 0) (hc : ∀ x ∈ E, ‖c x‖ ≤ 1 / rho (n x))
    {K : ℝ} (hrow : ∀ t : ℕ, t ∣ v → ∑ x ∈ E, rowMax a b (z x) t ^ 2 ≤ K) :
    ∑ x ∈ E, ‖c x * ∑ d ∈ I x, liftRow a b (z x) (n x) d‖ ^ 2 ≤
      (2 * Real.sqrt v.divisors.card) ^ 2 * K := by
  have hp (x) (hx : x ∈ E) :
      ‖c x * ∑ d ∈ I x, liftRow a b (z x) (n x) d‖ ≤ 2 * rowAll a b (z x) := by
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right (hc x hx) (norm_nonneg _)).trans ?_
    rw [div_mul_eq_mul_div, one_mul]
    exact coeff_uniform a b (z x) (hn x hx) hv (hI x hx) (rowAll a b (z x))
      (rowAll_nonneg _ _ _) (le_rowAll _ _ _)
  refine (sum_le_sum (fun x hx => pow_le_pow_left₀ (norm_nonneg _) (hp x hx) 2)).trans ?_
  simp only [mul_pow, ← mul_sum, Real.sq_sqrt (Nat.cast_nonneg _), mul_assoc]
  exact mul_le_mul_of_nonneg_left (rowAll_energy a b z E hrow) (sq_nonneg _)

theorem lift_harmonic_energy (hv : Odd v)
    (a : Γ → Vec u) (b : Γ → Vec v) (z : X → Γ → ℂ)
    (I : X → Finset ℕ)
    (hI : ∀ x ∈ E, ∀ d ∈ I x, Odd d ∧ d ≤ M ∧ u.Coprime (v * d))
    (hn : ∀ x ∈ E, n x ≠ 0) (hc : ∀ x ∈ E, ‖c x‖ ≤ 1 / rho (n x))
    {K : ℝ} (hrow : ∀ t : ℕ, t ∣ v → ∑ x ∈ E, rowMax a b (z x) t ^ 2 ≤ K) :
    ∑ x ∈ E, ‖c x * ∑ d ∈ I x, liftRow a b (z x) (n x) d‖ ^ 2 ≤
      (2 * harmonicMass M) ^ 2 * K := by
  rw [harmonicMass, mul_sum]
  refine weighted_majorant E (Icc 1 M) _ (fun h => 2 * (1 / (h : ℝ)))
    (fun h x => rowMax a b (z x) (h.gcd v)) (fun _ _ => by positivity) ?_
    (fun h _ => hrow _ (Nat.gcd_dvd_right h v))
  intro x hx
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right (hc x hx) (norm_nonneg _)).trans ?_
  rw [div_mul_eq_mul_div, one_mul]
  refine (coeff_harmonic a b (z x) (hn x hx) hv (hI x hx)
    (rowMax a b (z x)) (rowMax_nonneg _ _ _) (fun y r t _ => le_rowMax _ _ _ y r t)).trans_eq ?_
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end Odd4.Low
