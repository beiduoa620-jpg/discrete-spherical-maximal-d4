module

public import Odd4.Assembly.Inputs

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Assembly

/-!
# Subtracting the low-denominator contributions before decomposing

The same three low-denominator values are charged once at each centre.
A nonconstant piece later selects one of the two truncations.
-/

open Odd4.Low Odd4.Large Odd4.Recovery

variable {R : ℕ} {F : Point → ℝ} {M a : ℝ} {n : Point → ℕ}
  {x : Point} {E : Finset Point}

def base (R : ℕ) (n : Point → ℕ) (F : Point → ℝ) (x : Point) : ℝ :=
  ‖L Delta.weights R (n x) (toC F) x‖

def guardValue (R : ℕ) (n : Point → ℕ) (F : Point → ℝ) (M : ℝ) (x : Point) : ℝ :=
  base R n F x + (base R n (high R (1/4) M F) x + base R n (high R (9/10) M F) x)

def remainder (R : ℕ) (n : Point → ℕ) (F : Point → ℝ) (M : ℝ) (x : Point) : ℝ :=
  max (trim (n x) F x - guardValue R n F M x) 0

def cap (R : ℕ) (M : ℝ) : ℝ := M / (R : ℝ) ^ (19/10 : ℝ)

theorem base_nonneg (R : ℕ) (n : Point → ℕ) (F : Point → ℝ) (x : Point) :
    0 ≤ base R n F x := norm_nonneg _

theorem le_guard (R : ℕ) (n : Point → ℕ) (F : Point → ℝ) (M : ℝ) (x : Point) :
    base R n F x ≤ guardValue R n F M x :=
  le_add_of_nonneg_right (add_nonneg (base_nonneg ..) (base_nonneg ..))

theorem guard_nonneg (R : ℕ) (n : Point → ℕ) (F : Point → ℝ) (M : ℝ) (x : Point) :
    0 ≤ guardValue R n F M x := (base_nonneg ..).trans (le_guard ..)

theorem low_le_guard (ha : a = 9/10 ∨ a = 1/4) :
    base R n (low R a M F) x ≤ guardValue R n F M x := by
  rw [base,low,L_sub]
  refine (norm_sub_le _ _).trans ?_
  apply add_le_add_right
  rcases ha with rfl|rfl
  · exact le_add_of_nonneg_left (base_nonneg ..)
  · exact le_add_of_nonneg_right (base_nonneg ..)

theorem remainder_nonneg (R : ℕ) (n : Point → ℕ) (F : Point → ℝ) (M : ℝ) (x : Point) :
    0 ≤ remainder R n F M x := le_max_right _ _

theorem remainder_le_avg (hF : ∀ y, 0 ≤ F y) :
    remainder R n F M x ≤ avgR (n x) F x := by
  apply max_le _ (avgR_nonneg hF ..)
  exact (sub_le_self _ (guard_nonneg ..)).trans (trim_le_avgR _ hF _)

theorem avg_le_parts (hr : 64 ≤ R) (hn : n x ≤ 4 * R ^ 2) (hF : ∀ y, 0 ≤ F y) :
    avgR (n x) F x ≤ base R n F x + ‖T Delta.weights R (n x) (toC F) x‖ := by
  rw [← norm_avg_real hF, Delta.avg_split hr hn]
  exact norm_add_le _ _

theorem remainder_le_T (hr : 64 ≤ R) (hn : n x ≤ 4 * R ^ 2) (hF : ∀ y, 0 ≤ F y) :
    remainder R n F M x ≤ ‖T Delta.weights R (n x) (toC F) x‖ := by
  apply max_le _ (norm_nonneg _)
  rw [sub_le_iff_le_add, add_comm]
  exact (trim_le_avgR _ hF _).trans ((avg_le_parts hr hn hF).trans
    (add_le_add_left (le_guard ..) _))

theorem trim_except (R : ℕ) (n : Point → ℕ) (M a : ℝ) (z : Point)
    (hF : ∀ y, 0 ≤ F y) (x : Point) :
    trim (n x) F x ≤
      avgR (n x) (low R a M F) x + avgR (n x) (omitAt z (high R a M F)) x := by
  rw [← avgR_add]
  apply trim_le_avgR_except hF _ z
  · intro y hne
    simp only [Pi.add_apply,low,Pi.sub_apply,omitAt,ite_eq_right hne,sub_add_cancel,le_refl]
  · intro y
    exact add_nonneg (low_bounds hF y).1 (omit_bounds (fun u => (high_bounds hF u).1) z y).1

theorem remainder_high (hr : 64 ≤ R) (hn : n x ≤ 4 * R ^ 2)
    (hF : ∀ y, 0 ≤ F y) (ha : a = 9/10 ∨ a = 1/4) (z : Point) :
    remainder R n F M x ≤ ‖T Delta.weights R (n x) (toC (low R a M F)) x‖ +
      avgR (n x) (omitAt z (high R a M F)) x := by
  have hp : ∀ y, 0 ≤ high R a M F y := fun y => (high_bounds hF y).1
  apply max_le _ (add_nonneg (norm_nonneg _) (avgR_nonneg
    (fun y => (omit_bounds hp z y).1) _ _))
  have hl : ∀ y, 0 ≤ low R a M F y := fun y => (low_bounds hF y).1
  have h := (avg_le_parts hr hn hl).trans
    (add_le_add_left (low_le_guard (R := R) (n := n) (F := F) (x := x) (M := M) ha) _)
  linarith only [h, trim_except R n M a z hF x]

lemma cap_square {b t u c : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hc : b ≤ c) (h : b ≤ t + u) :
    b ^ 2 ≤ 2 * t ^ 2 + 2 * c * u := by
  have hi := mul_le_mul_of_nonneg_left h hb
  have hj := mul_le_mul_of_nonneg_right hc hu
  nlinarith [sq_nonneg (b - t)]


theorem raw_bound (hr : 0 < R)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ R ^ 2 ≤ n x)
    {G : Point → ℝ} (hg : ∀ y, 0 ≤ G y) :
    (∑ x ∈ E, avgR (n x) G x) ≤
      (∑ x ∈ E, ∑ v ∈ sphere (n x), G (x - v)) / (R : ℝ)^2 := by
  rw [sum_div]
  apply sum_le_sum
  intro x hx
  obtain ⟨ha,hl⟩ := hn x hx
  apply div_le_div_of_nonneg_left (sum_nonneg (fun _ _ => hg _)) (by positivity)
  exact le_trans (by exact_mod_cast hl : (R : ℝ)^2 ≤ n x)
    ((le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num : (1 : ℝ) ≤ 8)).trans
      (sphere_lower_real ha))

lemma cap_times_raw (hr : 0 < R) (M : ℝ) :
    cap R M * ((R : ℝ) ^ (19/5 : ℝ) * M / (R : ℝ) ^ 2) ≤
      M ^ 2 / (R : ℝ) ^ (1/3000 : ℝ) := by
  have hr1 : (1 : ℝ) ≤ R := by exact_mod_cast hr
  have hR : (0 : ℝ) < R := by positivity
  calc
    _ = M ^ 2 / (R : ℝ) ^ (1/10 : ℝ) := by
      have he : (R : ℝ) ^ (19 / 5 : ℝ) * (R : ℝ) ^ (1 / 10 : ℝ) =
          (R : ℝ) ^ (19 / 10 : ℝ) * (R : ℝ) ^ 2 := by
        rw [← Real.rpow_add hR, ← Real.rpow_natCast (R : ℝ) 2, ← Real.rpow_add hR]
        norm_num
      unfold cap
      field_simp
      nlinarith only [congrArg (fun z : ℝ => M^2*z) he]
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num))

theorem high_contribution (hr : 0 < R)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ R ^ 2 ≤ n x)
    (hM : 0 < M) (hF : ∀ y, 0 ≤ F y) (hf : ∑ y ∈ pad R, F y ^ 2 ≤ M ^ 2)
    (hs : Geometry.SphereBound R E n a) :
    ∃ z : Point, cap R M * (∑ x ∈ E, avgR (n x) (omitAt z (high R a M F)) x) ≤
      M ^ 2 / (R : ℝ) ^ (1/3000 : ℝ) := by
  obtain ⟨z,hz⟩ := hs
  let G := high R a M F
  have hp : ∀ y, 0 ≤ G y := fun y => (high_bounds hF y).1
  have ho : ∀ y, 0 ≤ omitAt z G y := fun y => (omit_bounds hp z y).1
  have hs2 := energy_smaller (fun y => omit_bounds hp z y)
    (energy_smaller (high_bounds hF) hf)
  have hraw := hz (omitAt z G) M hM.le ho (by simp [omitAt]) hs2
    (omitted_mass hr hM hF hf z)
  have h := (raw_bound hr hn ho).trans (div_le_div_of_nonneg_right hraw (sq_nonneg _))
  exact ⟨z, (mul_le_mul_of_nonneg_left h (show 0 ≤ cap R M by unfold cap; positivity)).trans
    (cap_times_raw hr M)⟩


theorem nonconstant_piece (hr : 64 ≤ R)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ R ^ 2 ≤ n x ∧ n x ≤ 4 * R ^ 2)
    (hM : 0 < M) (hF : ∀ y, 0 ≤ F y) (hf : ∑ y ∈ pad R, F y ^ 2 ≤ M ^ 2)
    (hc : ∀ x ∈ E, avgR (n x) F x ≤ cap R M)
    (ha : a = 9/10 ∨ a = 1/4) (hs : Geometry.SphereBound R E n a)
    (ht : ∑ x ∈ E, ‖T Delta.weights R (n x) (toC (low R a M F)) x‖ ^ 2 ≤
      M ^ 2 / (R : ℝ) ^ (1/3000 : ℝ)) :
    ∑ x ∈ E, remainder R n F M x ^ 2 ≤ 4 * (M ^ 2 / (R : ℝ) ^ (1/3000 : ℝ)) := by
  obtain ⟨z,hz⟩ := high_contribution (by omega)
    (fun x hx => ⟨(hn x hx).1,(hn x hx).2.1⟩) hM hF hf hs
  let G := omitAt z (high R a M F)
  have hg : ∀ y, 0 ≤ G y :=
    fun y => (omit_bounds (fun u => (high_bounds hF u).1) z y).1
  calc
    _ ≤ ∑ x ∈ E, (2 * ‖T Delta.weights R (n x) (toC (low R a M F)) x‖ ^ 2 +
          2 * cap R M * avgR (n x) G x) := by
      apply sum_le_sum
      intro x hx
      apply cap_square (remainder_nonneg ..) (avgR_nonneg hg ..)
        ((remainder_le_avg hF).trans (hc x hx))
      exact remainder_high hr (hn x hx).2.2 hF ha z
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum,mul_assoc]
      unfold G
      linarith only [ht,hz]


end Odd4.Assembly
