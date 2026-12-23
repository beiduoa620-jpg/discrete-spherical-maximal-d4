module

public import Odd4.Linearization
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
open Finset

namespace Odd4

/-!
# Restoring the deleted summand

We count a finite family of points with the same witness `y` in (1.6).
To avoid rounding a real radius, choose a largest squared distance attained
by this family. Its integer square root controls the ambient cube.
-/

def SphereLower : Prop := ∀ n : ℕ, Admissible n → 8 * n ≤ (sphere n).card

theorem mem_cube_sqrt {n : ℕ} {z : Point} (h : Q z ≤ (n : ℤ)) :
    z ∈ cube n.sqrt := by
  rw [mem_cube]
  intro i
  have hsq := (sq_le_Q z i).trans h
  rw [← Int.natAbs_sq] at hsq
  have hnat : (z i).natAbs ^ 2 ≤ n := by exact_mod_cast hsq
  have hle := Nat.le_sqrt.mpr (show (z i).natAbs * (z i).natAbs ≤ n by
    simpa only [sq] using hnat)
  have hi : ((z i).natAbs : ℤ) ≤ n.sqrt := by exact_mod_cast hle
  rw [Int.natCast_natAbs] at hi
  exact abs_le.mp hi

theorem card_cube_sqrt {n : ℕ} (h : 0 < n) : (cube n.sqrt).card ≤ 81 * n ^ 2 := by
  have hp := Nat.sqrt_pos.mpr h
  have hsq : n.sqrt ^ 2 ≤ n := by simpa only [sq] using Nat.sqrt_le n
  rw [card_cube]
  calc
    _ ≤ (3 * n.sqrt) ^ 4 := Nat.pow_le_pow_left (by omega) _
    _ = 81 * (n.sqrt ^ 2) ^ 2 := by ring
    _ ≤ 81 * n ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsq _)

/-- Counting measure of a lattice ball. -/
theorem card_ball_le (S : Finset Point) (y : Point) {n : ℕ} (hn : 0 < n)
    (h : ∀ x ∈ S, Q (x - y) ≤ (n : ℤ)) :
    S.card ≤ 81 * n ^ 2 := by
  refine le_trans (card_le_card_of_injOn (fun x => x - y) ?_ ?_) (card_cube_sqrt hn)
  · exact fun x hx => mem_cube_sqrt (h x hx)
  · exact fun _ _ _ _ he => by simpa using he

/-- All the centres in `S` use the same point `y`. The radii can be arbitrary. -/
theorem atom_fiber_bound (S : Finset Point) (n : Point → ℕ) (y : Point)
    {t b : ℝ} (ht : 0 < t) (hn : ∀ x ∈ S, 0 < n x)
    (h : ∀ x ∈ S, Q (x - y) = (n x : ℤ) ∧ 4 * t * n x < b) :
    (S.card : ℝ) * t ^ 2 ≤ (81 / 16 : ℝ) * b ^ 2 := by
  rcases S.eq_empty_or_nonempty with hempty | hne
  · subst S
    simp only [card_empty, Nat.cast_zero, zero_mul]
    positivity
  obtain ⟨x, hx, hmax⟩ := exists_max_image S n hne
  have hc : S.card ≤ 81 * n x ^ 2 := by
    apply card_ball_le S y (hn x hx)
    intro z hz
    rw [(h z hz).1]
    exact_mod_cast hmax z hz
  have hc' : (S.card : ℝ) ≤ 81 * (n x : ℝ) ^ 2 := by exact_mod_cast hc
  calc
    _ ≤ 81 * (n x : ℝ) ^ 2 * t ^ 2 :=
      mul_le_mul_of_nonneg_right hc' (sq_nonneg _)
    _ = (81 / 16 : ℝ) * (4 * t * n x) ^ 2 := by ring
    _ ≤ (81 / 16 : ℝ) * b ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (h x hx).2.le 2) (by norm_num)

/-- A finite-set version of the weak estimate for the second term of (1.6).
This is independent of Jacobi's formula. -/
theorem atom_bound {F : Point → ℝ} (hF : Summable (fun y => F y ^ 2))
    (S : Finset Point) (n : Point → ℕ) {t : ℝ} (ht : 0 < t)
    (hn : ∀ x ∈ S, 0 < n x)
    (h : ∀ x ∈ S, ∃ y : Point, Q (x - y) = (n x : ℤ) ∧ 4 * t * n x < F y) :
    (S.card : ℝ) * t ^ 2 ≤ (81 / 16 : ℝ) * energy F := by
  classical
  choose! w hw using h
  have hmap : ∀ x ∈ S, w x ∈ S.image w := fun x hx => mem_image_of_mem w hx
  calc
    _ = ∑ x ∈ S, t ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ = ∑ y ∈ S.image w, ∑ _x ∈ S with w _x = y, t ^ 2 :=
      (sum_fiberwise_of_maps_to hmap (fun _ => t ^ 2)).symm
    _ ≤ ∑ y ∈ S.image w, (81 / 16 : ℝ) * F y ^ 2 := by
      apply sum_le_sum
      intro y _
      rw [sum_const, nsmul_eq_mul]
      apply atom_fiber_bound _ n y ht
      · exact fun x hx => hn x (mem_filter.mp hx).1
      · intro x hx
        obtain ⟨hxS, hxy⟩ := mem_filter.mp hx
        rw [← hxy]
        exact hw x hxS
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hF.sum_le_tsum _ (fun _ _ => sq_nonneg _)) (by norm_num)

/-- When the discarded term contributes more than half the threshold, it
provides a point satisfying the strict inequality in `atom_bound`. -/
theorem atom_witness (hlower : SphereLower) {n : ℕ} (hn : Admissible n)
    {f : Point → ℂ} {x : Point} {t : ℝ} (ht : 0 < t)
    (h : t < ‖avg n f x‖) (hsmall : trim n (fun z => ‖f z‖) x ≤ t / 2) :
    ∃ y : Point, Q (x - y) = (n : ℤ) ∧ 4 * t * n < ‖f y‖ := by
  let F : Point → ℝ := fun z => ‖f z‖
  have hfull := h.trans_le (norm_avg_le n f x)
  change t < avgR n F x at hfull
  rw [← trim_add_largest] at hfull
  have hsplit : t / 2 < largest n F x / (sphere n).card := by
    change trim n F x ≤ t / 2 at hsmall
    linarith
  have hlarge := (lt_div_iff₀ (card_sphere_pos n)).mp hsplit
  have hc : 8 * (n : ℝ) ≤ (sphere n).card := by exact_mod_cast hlower n hn
  obtain ⟨v, hv, hvmax⟩ := largest_attained n F x
  refine ⟨x - v, ?_, ?_⟩
  · rw [sub_sub_cancel]
    exact mem_sphere.mp hv
  · rw [hvmax] at hlarge
    calc
      4 * t * (n : ℝ) = t / 2 * (8 * n) := by ring
      _ ≤ t / 2 * (sphere n).card := mul_le_mul_of_nonneg_left hc (by positivity)
      _ < _ := hlarge

theorem selected_weak_bound {C : ℝ} (hlin : LinearizedTrim C) (hlower : SphereLower)
    {f : Point → ℂ} (hf : Summable (fun y => ‖f y‖ ^ 2)) {t : ℝ} (ht : 0 < t)
    (E : Finset Point) (n : Point → ℕ) (hn : ∀ x ∈ E, Admissible (n x))
    (h : ∀ x ∈ E, t < ‖avg (n x) f x‖) :
    (E.card : ℝ) * t ^ 2 ≤ (4 * C + 81 / 16) * ∑' y, ‖f y‖ ^ 2 := by
  let F : Point → ℝ := fun z => ‖f z‖
  let S := E.filter (fun x => t / 2 < trim (n x) F x)
  let T := E.filter (fun x => ¬ t / 2 < trim (n x) F x)
  have hS : (S.card : ℝ) * t ^ 2 ≤ 4 * (C * energy F) := by
    calc
      _ = ∑ _x ∈ S, t ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, 4 * trim (n x) F x ^ 2 := by
        apply sum_le_sum
        intro x hx
        have hx' : t / 2 < trim (n x) F x := (mem_filter.mp hx).2
        nlinarith [pow_le_pow_left₀ (by positivity) hx'.le 2]
      _ ≤ 4 * (C * energy F) := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact hlin F (fun _ => norm_nonneg _) hf S n
          (fun x hx => hn x (mem_filter.mp hx).1)
  have hT : (T.card : ℝ) * t ^ 2 ≤ (81 / 16 : ℝ) * energy F := by
    refine atom_bound hf T n ht (fun x hx => (hn x (mem_filter.mp hx).1).pos) ?_
    intro x hx
    obtain ⟨hxE, hxT⟩ := mem_filter.mp hx
    exact atom_witness hlower (hn x hxE) ht (h x hxE) (le_of_not_gt hxT)
  have hcard : S.card + T.card = E.card := card_filter_add_card_filter_not _
  change (E.card : ℝ) * t ^ 2 ≤ (4 * C + 81 / 16) * energy F
  rw [← hcard, Nat.cast_add, add_mul, add_mul, mul_assoc 4 C]
  exact add_le_add hS hT

/-- Pass from a uniform finite-subset estimate to a genuine cardinality bound.
The separate finiteness assertion prevents `Set.ncard` at infinity from being used. -/
theorem finite_ncard_of_finset_bound {α : Type*} (E : Set α) {B : ℝ}
    (h : ∀ T : Finset α, (T : Set α) ⊆ E → (T.card : ℝ) ≤ B) :
    E.Finite ∧ (E.ncard : ℝ) ≤ B := by
  have hf : E.Finite := by
    by_contra hi
    obtain ⟨N, hN⟩ := exists_nat_gt B
    obtain ⟨T, hT, hcard⟩ := Set.Infinite.exists_subset_card_eq hi N
    exact hN.not_ge (hcard ▸ h T hT)
  refine ⟨hf, ?_⟩
  rw [Set.ncard_eq_toFinset_card E hf]
  exact h hf.toFinset (by rw [hf.coe_toFinset])

/-- Corollary 1.2 for every nonempty subfamily of admissible squared radii. -/
theorem weak22_of_linearized {C : ℝ} (hlin : LinearizedTrim C) (hlower : SphereLower)
    {A : ℕ → Prop} (hne : ∃ n, A n) (hA : ∀ n, A n → Admissible n) :
    Weak22 A (4 * C + 81 / 16) := by
  classical
  intro f hf t ht E
  apply finite_ncard_of_finset_bound
  intro S hS
  have hw : ∀ x ∈ S, ∃ n, A n ∧ t < ‖avg n f x‖ :=
    fun x hx => (lt_maximal_iff hne hf x t).mp (hS hx)
  choose! n hn using hw
  have hbound := selected_weak_bound hlin hlower hf ht S n
    (fun x hx => hA _ (hn x hx).1) (fun x hx => (hn x hx).2)
  rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos ht)]
  exact hbound

theorem weak22_both_of_strong {C : ℝ} (hstrong : TrimmedStrong C)
    (hlower : SphereLower) :
    Weak22 (fun n : ℕ => Odd n) (4 * C + 81 / 16) ∧
      Weak22 Admissible (4 * C + 81 / 16) := by
  have hlin := (linearizedTrim_iff_trimmedStrong C).mpr hstrong
  exact ⟨weak22_of_linearized hlin hlower ⟨1, odd_one⟩ (fun _ => admissible_of_odd),
    weak22_of_linearized hlin hlower ⟨1, admissible_one⟩ (fun _ hn => hn)⟩

end Odd4
