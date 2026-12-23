module

public import Odd4.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section

noncomputable section
open Finset

namespace Odd4

/-!
The probability averages and the endpoint statements. We work directly with
functions on the counting space. Square summability is an explicit hypothesis
whenever we use an infinite sum in ℝ.
-/

/-- The squared radii used in the main theorem. In particular, zero is excluded. -/
abbrev Admissible (n : ℕ) : Prop := ¬ 4 ∣ n

theorem Admissible.pos {n : ℕ} (h : Admissible n) : 0 < n :=
  Nat.pos_of_ne_zero (fun hn => h (hn ▸ dvd_zero 4))

theorem admissible_one : Admissible 1 := by decide

theorem admissible_of_odd {n : ℕ} (ho : Odd n) : Admissible n := by
  obtain ⟨k, hk⟩ := ho
  rintro ⟨m, hm⟩
  omega

theorem card_cube (r : ℕ) : (cube r).card = (2 * r + 1) ^ 4 := by
  unfold cube
  rw [Fintype.card_piFinset_const, Int.card_Icc]
  congr 1
  omega

theorem card_sphere_pos (n : ℕ) : 0 < ((sphere n).card : ℝ) := by
  exact_mod_cast sphere_card_pos n

/-- The full probability average, with the variable in the sphere centred at zero. -/
def avg (n : ℕ) (f : Point → ℂ) (x : Point) : ℂ :=
  (∑ v ∈ sphere n, f (x - v)) / ((sphere n).card : ℂ)

def avgR (n : ℕ) (F : Point → ℝ) (x : Point) : ℝ :=
  (∑ v ∈ sphere n, F (x - v)) / ((sphere n).card : ℝ)

/-- The value of one largest summand, without the normalisation. -/
def largest (n : ℕ) (F : Point → ℝ) (x : Point) : ℝ :=
  (sphere n).sup' (sphere_nonempty n) (fun v => F (x - v))

/-- Equation (1.2). Ties do not change the number of deleted summands. -/
def trim (n : ℕ) (F : Point → ℝ) (x : Point) : ℝ :=
  ((∑ v ∈ sphere n, F (x - v)) - largest n F x) / ((sphere n).card : ℝ)

/-- For bdd-above nonempty ranges this is the usual real supremum. -/
def maximal (A : ℕ → Prop) (f : Point → ℂ) (x : Point) : ℝ :=
  ⨆ n : {n // A n}, ‖avg n.val f x‖

def trimmedMax (F : Point → ℝ) (x : Point) : ℝ :=
  ⨆ n : {n // Admissible n}, trim n.val F x

/-- Squared norm, used only for square-summable arguments. -/
def energy (F : Point → ℝ) : ℝ := ∑' y, F y ^ 2

/-- A constant in this predicate bounds the **square** of the operator norm. -/
def LinearizedTrim (C : ℝ) : Prop :=
  ∀ F : Point → ℝ, (∀ x, 0 ≤ F x) → Summable (fun y => F y ^ 2) →
    ∀ (E : Finset Point) (n : Point → ℕ), (∀ x ∈ E, Admissible (n x)) →
      ∑ x ∈ E, trim (n x) F x ^ 2 ≤ C * energy F

def TrimmedStrong (C : ℝ) : Prop :=
  ∀ F : Point → ℝ, (∀ x, 0 ≤ F x) → Summable (fun y => F y ^ 2) →
    Summable (fun x => trimmedMax F x ^ 2) ∧ energy (trimmedMax F) ≤ C * energy F

/-- Finiteness is part of the conclusion, since `Set.ncard` by itself assigns
value zero to infinite sets. The exponent and the threshold both remain explicit. -/
def Weak22 (A : ℕ → Prop) (C : ℝ) : Prop :=
  ∀ f : Point → ℂ, Summable (fun y => ‖f y‖ ^ 2) → ∀ t : ℝ, 0 < t →
    let E := {x | t < maximal A f x}
    E.Finite ∧ (E.ncard : ℝ) ≤ C * (t ^ 2)⁻¹ * ∑' y, ‖f y‖ ^ 2

theorem largest_attained (n : ℕ) (F : Point → ℝ) (x : Point) :
    ∃ v ∈ sphere n, largest n F x = F (x - v) :=
  exists_mem_eq_sup' (sphere_nonempty n) _

theorem le_largest (n : ℕ) (F : Point → ℝ) (x v : Point) (hv : v ∈ sphere n) :
    F (x - v) ≤ largest n F x :=
  le_sup' (fun w => F (x - w)) hv

theorem largest_nonneg (n : ℕ) {F : Point → ℝ} (hF : ∀ z, 0 ≤ F z) (x : Point) :
    0 ≤ largest n F x := by
  obtain ⟨v, _, hv⟩ := largest_attained n F x
  rw [hv]
  exact hF _

theorem trim_nonneg (n : ℕ) {F : Point → ℝ} (hF : ∀ z, 0 ≤ F z) (x : Point) :
    0 ≤ trim n F x := by
  obtain ⟨v, hv, h⟩ := largest_attained n F x
  unfold trim
  rw [h]
  exact div_nonneg (sub_nonneg.mpr (single_le_sum (f := fun u => F (x - u))
    (fun u _ => hF _) hv)) (card_sphere_pos n).le

theorem trim_add_largest (n : ℕ) (F : Point → ℝ) (x : Point) :
    trim n F x + largest n F x / (sphere n).card = avgR n F x := by
  unfold trim avgR
  rw [← add_div, sub_add_cancel]

theorem trim_le_avgR (n : ℕ) {F : Point → ℝ} (hF : ∀ z, 0 ≤ F z) (x : Point) :
    trim n F x ≤ avgR n F x := by
  rw [← trim_add_largest]
  exact le_add_of_nonneg_right (div_nonneg (largest_nonneg n hF x) (card_sphere_pos n).le)

theorem norm_avg_le (n : ℕ) (f : Point → ℂ) (x : Point) :
    ‖avg n f x‖ ≤ avgR n (fun y => ‖f y‖) x := by
  unfold avg avgR
  rw [norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (card_sphere_pos n).le

theorem avgR_le {F : Point → ℝ} {b : ℝ} (hb : ∀ y, F y ≤ b) (n : ℕ) (x : Point) :
    avgR n F x ≤ b := by
  rw [avgR, div_le_iff₀ (card_sphere_pos n), mul_comm]
  simpa only [sum_const, nsmul_eq_mul] using
    (sum_le_sum (s := sphere n) (f := fun v => F (x - v)) (g := fun _ => b)
      (fun _ _ => hb _))

theorem energy_nonneg (F : Point → ℝ) : 0 ≤ energy F :=
  tsum_nonneg fun _ => sq_nonneg _

theorem le_energy {F : Point → ℝ} (hF : Summable (fun y => F y ^ 2)) (y : Point) :
    F y ^ 2 ≤ energy F :=
  hF.le_tsum y (fun z _ => sq_nonneg (F z))

theorem point_le_energy {F : Point → ℝ} (hF : Summable (fun y => F y ^ 2)) (y : Point) :
    F y ≤ energy F + 1 := by
  nlinarith [le_energy hF y, sq_nonneg (F y - 1)]

theorem bdd_avg_norm (A : ℕ → Prop) {f : Point → ℂ} (hf : Summable (fun y => ‖f y‖ ^ 2))
    (x : Point) : BddAbove (Set.range (fun n : {n // A n} => ‖avg n.val f x‖)) := by
  refine ⟨energy (fun y => ‖f y‖) + 1, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (norm_avg_le _ _ _).trans (avgR_le (point_le_energy (F := fun y => ‖f y‖) hf) _ _)

theorem bdd_trim {F : Point → ℝ} (h0 : ∀ z, 0 ≤ F z)
    (hF : Summable (fun y => F y ^ 2)) (x : Point) :
    BddAbove (Set.range (fun n : {n // Admissible n} => trim n.val F x)) := by
  refine ⟨energy F + 1, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (trim_le_avgR _ h0 _).trans (avgR_le (point_le_energy hF) _ _)

theorem lt_maximal_iff {A : ℕ → Prop} (hA : ∃ n, A n) {f : Point → ℂ}
    (hf : Summable (fun y => ‖f y‖ ^ 2)) (x : Point) (t : ℝ) :
    t < maximal A f x ↔ ∃ n, A n ∧ t < ‖avg n f x‖ := by
  unfold maximal iSup
  rw [lt_csSup_iff (bdd_avg_norm A hf x) (Set.range_nonempty_iff_nonempty.mpr
      (by obtain ⟨n, hn⟩ := hA; exact ⟨⟨n, hn⟩⟩))]
  constructor
  · rintro ⟨_, ⟨⟨n, hn⟩, rfl⟩, h⟩
    exact ⟨n, hn, h⟩
  · rintro ⟨n, hn, h⟩
    exact ⟨_, ⟨⟨n, hn⟩, rfl⟩, h⟩

end Odd4
