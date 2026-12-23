module

public import Odd4.Levels.Summation

/-!
# The polynomial large-denominator estimate

Choose all numerical constants before the radius, coefficient array, centres
and input. For nonconstant quadratics we discard the heavy congruence pairs.
For constants we use the fourth moment of Kloosterman sums outside the set
of denominators having a small chosen squarefree divisor.
-/

@[expose] public section

noncomputable section

namespace Odd4.Levels

open Finset Odd4.Large

set_option exponentiation.threshold 100000

variable {R u k p₀ d : ℕ} {E : Finset Point} {n : Point → ℕ}
  {f : Point → ℂ} {M A₀ C : ℝ} {W : Low.Weights}

theorem Scale.fixed_case (h : Scale R u k) (hW : Low.WeightLaws W A₀) (hR : 64 ≤ R)
    (hcost : (6 * transferCost A₀ ^ 2)^8 ≤ u)
    (hE : ∀ x ∈ E, Recovery.InBox R x)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ R^2 ≤ n x ∧ n x ≤ 4*R^2)
    {c : ℤ} (hd : 0 < d) (hconst : ∀ x ∈ E, (d : ℤ) * n x = c)
    (hf : (∑ y ∈ pad R, ‖f y‖ ^ 2) ≤ M ^ 2) :
    (∑ x ∈ E, ‖Low.T W R (n x) f x‖ ^ 2) ≤ M ^ 2 / (R : ℝ) ^ (1/6 : ℝ) := by
  by_cases he : E.Nonempty
  · obtain ⟨x₀,hx₀⟩ := he
    let r := n x₀
    have hr (x : Point) (hx : x ∈ E) : n x = r := by
      have h₀ : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
      exact_mod_cast (mul_left_cancel₀ h₀ ((hconst x hx).trans (hconst x₀ hx₀).symm))
    have hlow : 0 < r := (pow_pos h.radius_pos 2).trans_le (hn x₀ hx₀).2.1
    let D := r * Nat.factorial 2
    have hD : 0 < D := Nat.mul_pos hlow (Nat.factorial_pos _)
    have hD' : D ≤ R^10 := by
      have hi := Nat.mul_le_mul_right (Nat.factorial 2) (hn x₀ hx₀).2.2
      refine hi.trans ?_
      rw [show Nat.factorial 2 = 2 by decide, mul_right_comm, show 4 * 2 = 8 by decide]
      have h₁ : 8 ≤ R := by omega
      exact (Nat.mul_le_mul_right _ h₁).trans
        ((pow_succ' R 2).symm.le.trans (Nat.pow_le_pow_right h.radius_pos (by decide)))
    let B := (denominators R).filter fun q ↦ (factors D q).modulus < u^3000
    have hb : B.card * u ^ 1401 ≤ R := h.count_fixed hD hD'
    have hr' : 0 < R := h.radius_pos
    refine h.sum_blocks hW hR (by positivity) (h.constant_cost hcost) hE hn hf B hb ?_
    intro q hq hq' hgood
    have hm : u ^ 3000 ≤ (factors D q).modulus :=
      le_of_not_gt (fun e ↦ hgood (mem_filter.mpr ⟨hq',e⟩))
    exact h.fixed_block (factors D q) (denominator_upper hq') hr hf hm
  · rw [not_nonempty_iff_eq_empty.mp he, sum_empty]
    positivity

theorem Scale.level_case (h : Scale R u k) (hW : Low.WeightLaws W A₀) (hR : 64 ≤ R)
    (hcost : (6 * transferCost A₀ ^ 2)^8 ≤ u)
    (hpoly : FiniteBound p₀ C) (hC : 1 ≤ C) (hc : C ≤ (2 : ℝ)^k)
    (hu : (16 : ℝ)^81 ≤ u) (hD : 0 < d) (hD' : d * p₀.factorial ≤ R^10)
    (hE : ∀ x ∈ E, Recovery.InBox R x)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ R^2 ≤ n x ∧ n x ≤ 4*R^2)
    {A : Fin 4 → Point} {l : Point} {c : ℤ}
    (hA : ∀ i j, A i j = A j i) (hfit : ∀ x ∈ E, (d : ℤ)*n x = Recovery.quad A l c x)
    (hP : ∀ y ∈ pad R, ∀ z ∈ pad R,
      (Recovery.quad A l c y - Recovery.quad A l c z).natAbs ≤ R^10)
    (hM : 0 < M) (hf : (∑ y ∈ pad R, ‖f y‖ ^ 2) ≤ M ^ 2)
    (hl : ∀ s : ℤ, (∑ y ∈ pad R with Recovery.quad A l c y = s, ‖f y‖ ^ 2) ≤
      M ^ 2 / (R : ℝ) ^ (1/8 : ℝ)) :
    (∑ x ∈ E, ‖Low.T W R (n x) f x‖ ^ 2) ≤ M ^ 2 / (R : ℝ) ^ (1/3000 : ℝ) := by
  let D := d * p₀.factorial
  have hp : 0 < D := Nat.mul_pos hD (Nat.factorial_pos _)
  have hb := h.count_heavy hp hD' hP hM hf hl
  have hr' := h.radius_pos
  refine h.sum_blocks hW hR (by positivity) (h.polynomial_cost hcost) hE hn hf _ hb ?_
  intro q hq hq' hgood
  exact h.poly_block (factors D q) hpoly hC hc hu (denominator_upper hq') hA hfit hM.le hf
    (le_of_not_gt fun e ↦ hgood (mem_filter.mpr ⟨hq',e⟩))

/-- Sections 12–14, in the uniform local form used for the small input. -/
theorem estimate : Statement := by
  intro W A₀ hW
  obtain ⟨p₀,C,hC,hpoly⟩ := finite_bound
  obtain ⟨K,hK⟩ := exists_nat_gt C
  let k := 416 + K
  have hk : 416 ≤ k := Nat.le_add_right _ _
  have hc : C ≤ (2 : ℝ)^k := by
    refine hK.le.trans ?_
    exact_mod_cast (Nat.le_add_left K 416).trans (Nat.lt_two_pow_self (n := k)).le
  obtain ⟨L,hL⟩ := exists_nat_gt ((16 : ℝ)^81 + (6 * transferCost A₀ ^ 2)^8)
  obtain ⟨R₀,hR₀⟩ := Scale.eventually k L hk
  refine ⟨1, max R₀ (max 546 p₀.factorial), ?_⟩
  intro R B hR _ hBR E n hE hn A l c d hd hdB hsym hA hl hconst hfit f M hM hf hlevels
  rw [pow_one] at hBR
  obtain ⟨h1,h2⟩ := max_le_iff.mp hR
  obtain ⟨h3,h4⟩ := max_le_iff.mp h2
  have hr : 64 ≤ R := by omega
  obtain ⟨u,hLu,h⟩ := hR₀ R h1
  have hu := hL.le.trans (Nat.cast_le.mpr hLu)
  have hu₁ : (16 : ℝ)^81 ≤ u := (le_add_of_nonneg_right (by positivity)).trans hu
  have hu₂ : (6 * transferCost A₀ ^ 2)^8 ≤ u :=
    (le_add_of_nonneg_left (by positivity)).trans hu
  rcases hM.eq_or_lt with hzero | hpos
  · subst M
    have hr' := h.radius_pos
    refine h.sum_blocks hW hr (by positivity) (h.polynomial_cost hu₂) hE hn hf ∅ (by simp) ?_
    intro q hq _ _
    simpa using (full_block (E := E) (n := n) (q := q) hf)
  by_cases hdeg : A ≠ 0 ∨ l ≠ 0
  · have hD : d * p₀.factorial ≤ R^10 :=
      (Nat.mul_le_mul (hdB.trans hBR) h4).trans
        ((sq R).symm.le.trans (Nat.pow_le_pow_right h.radius_pos (by decide)))
    exact h.level_case hW hr hu₂ hpoly hC hc hu₁ hd hD hE hn hsym hfit
      (quad_diff_bound h3 hBR hA hl hconst) hpos hf (hlevels hdeg)
  · push Not at hdeg
    obtain ⟨rfl,rfl⟩ := hdeg
    refine (h.fixed_case hW hr hu₂ hE hn hd
      (c := c) (fun x hx ↦ by simpa [Recovery.quad] using hfit x hx) hf).trans ?_
    have hr1 : (1 : ℝ) ≤ R := by exact_mod_cast h.radius_pos
    have hr' := h.radius_pos
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num))


/-- The fixed-radius estimate of Section 14. The norm gain is R^(-1/12)
and the squared-energy gain is R^(-1/6). -/
theorem fixed_radius (hW : Low.WeightLaws W A₀) :
    ∃ R₀ : ℕ, ∀ R ≥ R₀, ∀ (E : Finset Point) (m : ℕ),
      (∀ x ∈ E, Recovery.InBox R x) →
      Admissible m → R ^ 2 ≤ m → m ≤ 4 * R ^ 2 →
      ∀ (f : Point → ℂ) (M : ℝ), (∑ y ∈ pad R, ‖f y‖ ^ 2) ≤ M ^ 2 →
        (∑ x ∈ E, ‖Low.T W R m f x‖ ^ 2) ≤ M ^ 2 / (R : ℝ) ^ (1/6 : ℝ) := by
  obtain ⟨L,hL⟩ := exists_nat_gt ((6 * transferCost A₀ ^ 2)^8)
  obtain ⟨R₀,hR₀⟩ := Scale.eventually 416 L le_rfl
  refine ⟨max R₀ 64,fun R hr E m hE ha hl hu f M hf => ?_⟩
  obtain ⟨h1,h2⟩ := max_le_iff.mp hr
  obtain ⟨u,hu',h⟩ := hR₀ R h1
  exact h.fixed_case (n := fun _ => m) hW h2 (hL.le.trans (Nat.cast_le.mpr hu'))
    hE (fun _ _ => ⟨ha,hl,hu⟩) (d := 1) (c := m) (by decide) (fun _ _ => by simp) hf


end Odd4.Levels
