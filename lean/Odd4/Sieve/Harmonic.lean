module

public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Sieve

/-!
# The reciprocal weight of the multiples of d

On (X,Y] the discrepancy from density 1/d costs at most 1/X,
uniformly even for divisors larger than X. We use this estimate before
summing the inclusion-exclusion terms.
-/

def mass (S : Finset ℕ) : ℝ := ∑ n ∈ S, 1 / (n : ℝ)

theorem mass_nonneg (S : Finset ℕ) : 0 ≤ mass S := sum_nonneg fun _ _ => by positivity

theorem mass_mono {S T : Finset ℕ} (h : S ⊆ T) : mass S ≤ mass T :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

theorem mass_union (S T : Finset ℕ) : mass (S ∪ T) ≤ mass S + mass T := by
  have he : mass (S ∪ T) + mass (S ∩ T) = mass S + mass T := sum_union_inter
  exact le_trans (le_add_of_nonneg_right (mass_nonneg (S ∩ T))) he.le

theorem mass_biUnion {ι : Type*} (S : Finset ι) (f : ι → Finset ℕ) :
    mass (S.biUnion f) ≤ ∑ i ∈ S, mass (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mass]
  | @insert i S hi ih =>
    rw [biUnion_insert, sum_insert hi]
    exact (mass_union _ _).trans (add_le_add le_rfl ih)

theorem mass_Icc (X : ℕ) : mass (Icc 1 X) = (harmonic X : ℝ) := by
  simp only [mass, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]

theorem mass_Ioc {X Y : ℕ} (h : X ≤ Y) :
    mass (Ioc X Y) = (harmonic Y : ℝ) - (harmonic X : ℝ) := by
  rw [eq_sub_iff_add_eq, ← mass_Icc, ← mass_Icc]
  have hd : Disjoint (Ioc X Y) (Icc 1 X) := by
    rw [disjoint_left]
    intro k hk hk'
    exact (mem_Ioc.mp hk).1.not_ge (mem_Icc.mp hk').2
  have hu : Ioc X Y ∪ Icc 1 X = Icc 1 Y := by
    ext
    simp only [mem_union, mem_Icc, mem_Ioc]
    omega
  rw [mass, mass, ← sum_union hd, hu]
  rfl

theorem mass_Ioc_bound {X Y : ℕ} (hx : 0 < X) (hxy : X ≤ Y) :
    mass (Ioc X Y) ≤ 1 + Real.log ((Y : ℝ) / X) := by
  have hy := hx.trans_le hxy
  have hlo := log_add_one_le_harmonic X
  have hlo' : Real.log X ≤ Real.log ↑(X + 1) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ X)
  rw [mass_Ioc hxy, Real.log_div (by positivity) (by positivity)]
  linarith [harmonic_le_one_add_log Y]

def residual (d n : ℕ) : ℝ := ((n % d : ℕ) : ℝ) / d

theorem residual_bounds {d : ℕ} (hd : 0 < d) (n : ℕ) :
    0 ≤ residual d n ∧ residual d n ≤ 1 :=
  ⟨by unfold residual; positivity, (div_le_one (by positivity : 0 < (d : ℝ))).mpr
    (by exact_mod_cast (Nat.mod_lt n hd).le)⟩

theorem residual_step {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (if d ∣ n + 1 then (1 : ℝ) else 0) - 1 / d =
      residual d n - residual d (n+1) := by
  have h := Nat.mod_lt n hd
  have hi := Nat.mod_add_mod n d 1
  rw [residual, residual]
  rcases (Nat.succ_le_of_lt h).eq_or_lt with he | he
  · have hzero : (n + 1) % d = 0 := by
      rw [← hi, show n % d + 1 = d from he, Nat.mod_self]
    rw [ite_eq_left (Nat.dvd_of_mod_eq_zero hzero), hzero, Nat.cast_zero, zero_div, sub_zero]
    have hc : ((n % d : ℕ) : ℝ) + 1 = d := by exact_mod_cast he
    field_simp
    linarith
  · have hn : (n + 1) % d = n % d + 1 := by rw [← hi, Nat.mod_eq_of_lt he]
    have hnd : ¬ d ∣ n + 1 := by
      intro hh
      have hh' := Nat.mod_eq_zero_of_dvd hh
      omega
    rw [ite_eq_right hnd, hn, Nat.cast_add, Nat.cast_one]
    ring

def discrepancy (d X Y : ℕ) : ℝ :=
  mass ((Ioc X Y).filter (d ∣ ·)) - mass (Ioc X Y) / d

private theorem discrepancy_succ {d X Y : ℕ} (hd : 0 < d) (h : X ≤ Y) :
    discrepancy d X (Y+1) + residual d (Y+1) / (Y+1 : ℕ) =
      discrepancy d X Y + residual d Y / (Y+1 : ℕ) := by
  have hs := residual_step hd Y
  simp only [discrepancy, mass, sum_filter, sum_Ioc_succ_top h]
  have he : (if d ∣ Y + 1 then (1 : ℝ) / (Y+1 : ℕ) else 0) =
      (if d ∣ Y + 1 then (1 : ℝ) else 0) / (Y+1 : ℕ) := by
    split <;> simp
  rw [he, sub_eq_iff_eq_add.mp hs]
  ring

theorem discrepancy_bound {d X Y : ℕ} (hd : 0 < d) (hX : 0 < X) (h : X ≤ Y) :
    |discrepancy d X Y| ≤ 1 / X := by
  have aux (y : ℕ) (hy : X ≤ y) :
      1 / (y : ℝ) - 1 / X ≤ discrepancy d X y + residual d y / y ∧
      discrepancy d X y + residual d y / y ≤ 1 / X := by
    induction y, hy using Nat.le_induction with
    | base =>
      have hu := residual_bounds hd X
      simp only [discrepancy, mass, Ioc_self, filter_empty, sum_empty, zero_div,
        sub_self, zero_add]
      exact ⟨div_nonneg hu.1 (by positivity), div_le_div_of_nonneg_right hu.2 (by positivity)⟩
    | succ y hy ih =>
      rw [discrepancy_succ hd hy]
      have hpos : 0 < (y : ℝ) := by exact_mod_cast hX.trans_le hy
      have hdec : (1 : ℝ) / (y+1 : ℕ) ≤ 1 / y :=
        one_div_le_one_div_of_le hpos (by exact_mod_cast Nat.le_succ y)
      have hu := residual_bounds hd y
      have hdiff := mul_le_mul_of_nonneg_right hu.2 (sub_nonneg.mpr hdec)
      have hdec' := mul_le_mul_of_nonneg_left hdec hu.1
      rw [mul_sub, one_mul, mul_one_div, mul_one_div] at hdiff
      rw [mul_one_div, mul_one_div] at hdec'
      constructor <;> linarith [ih.1, ih.2]
  have hboth := aux Y h
  have hu := residual_bounds hd Y
  have hupper := div_le_div_of_nonneg_right hu.2 (Nat.cast_nonneg Y : 0 ≤ (Y : ℝ))
  have hlower := div_nonneg hu.1 (Nat.cast_nonneg Y : 0 ≤ (Y : ℝ))
  rw [abs_le]
  constructor <;> linarith [hboth.1, hboth.2]

end Odd4.Sieve
