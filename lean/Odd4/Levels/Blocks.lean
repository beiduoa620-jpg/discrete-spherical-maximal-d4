module

public import Odd4.Levels.Reduction
public import Odd4.Finite.Fixed

/-!
# Uniform block estimates

The contracted input g on a block has the same energy after injection into the
finite group. For a polynomial graph its joint level sets pull back to sets on
which all pairwise differences of integer values are divisible by the chosen
modulus. For a constant selector only the size of that modulus is needed.
-/

@[expose] public section

noncomputable section

namespace Odd4.Levels

open Finset Odd4.Large Odd4.Finite

set_option exponentiation.threshold 100000

variable {q R u k d p₀ : ℕ} {E X I : Finset Point} {n : Point → ℕ}
  {f g : Point → ℂ} {M C : ℝ} {A : Fin 4 → Point} {l : Point} {c : ℤ}

theorem block_norm [NeZero q] (hi : I ⊆ pad R) (hinj : Set.InjOn (residue q) ↑I)
    (hg : ∀ y ∈ I, ‖g y‖ ≤ ‖f y‖) (hf : (∑ y ∈ pad R, ‖f y‖ ^ 2) ≤ M ^ 2) :
    (∑ z, ‖liftInput q I g z‖ ^ 2) ≤ M ^ 2 := by
  rw [liftInput_norm hinj]
  exact (sum_le_sum (fun y hy ↦ pow_le_pow_left₀ (norm_nonneg _) (hg y hy) 2)).trans
    ((sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ ↦ sq_nonneg _)).trans hf)

theorem full_block [NeZero q] (hf : (∑ y ∈ pad R, ‖f y‖ ^ 2) ≤ M ^ 2) :
    BlockBound R q E n f (16 * M ^ 2) := by
  intro X _ hx I hi hi' g hg
  rw [energy_image hx]
  exact (V_select _ _ _).trans (mul_le_mul_of_nonneg_left (block_norm hi hi' hg hf)
    (by norm_num))

theorem Scale.poly_algebra (h : Scale R u k) (hM : 0 ≤ M)
    {e b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ M ^ 2)
    (hC : 0 ≤ C) (hc : C ≤ u) (hu : (16 : ℝ) ^ 81 ≤ u)
    (hpow : e ^ 81 ≤ 16 ^ 81 * C * (b ^ 80 * Real.sqrt b * (M / (u : ℝ)^245))) :
    e ≤ M ^ 2 / (u : ℝ)^3 := by
  have hp := h.u_pos
  have hs : Real.sqrt b ≤ M := (Real.sqrt_le_iff).mpr ⟨hM, hb'⟩
  apply le_of_pow_le_pow_left₀ (by decide : 81 ≠ 0) (by positivity)
  refine hpow.trans ?_
  calc
    _ ≤ ((u : ℝ) * u) * ((M ^ 2) ^ 80 * M * (M / (u : ℝ)^245)) := by
      exact mul_le_mul (mul_le_mul hu hc hC hp.le)
        (mul_le_mul_of_nonneg_right
          (mul_le_mul (pow_le_pow_left₀ hb hb' 80) hs (Real.sqrt_nonneg _) (by positivity))
          (by positivity)) (by positivity) (by positivity)
    _ = (M ^ 2 / (u : ℝ)^3)^81 := by field_simp

theorem Scale.fixed_algebra (h : Scale R u k) {b : ℝ} (hb : b ≤ M ^ 2)
    {e : ℕ} (hc : C ≤ u) (he : u ^ 3000 ≤ e) :
    Real.sqrt (C / (e : ℝ)) * (16 * b) ≤ M ^ 2 / (u : ℝ)^1400 := by
  have hp := h.u_pos
  have he' : (u : ℝ)^3000 ≤ e := by exact_mod_cast he
  have he0 : 0 < (e : ℝ) := (pow_pos hp _).trans_le he'
  have hs : Real.sqrt (C / (e : ℝ)) ≤ 1 / (16 * (u : ℝ)^1400) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    rw [div_pow, one_pow, div_le_div_iff₀ he0 (by positivity), one_mul]
    have h16 : (16 : ℝ) ≤ u := by exact_mod_cast h.big
    refine le_trans (mul_le_mul hc (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right h16 (by positivity)) 2) (by positivity) hp.le) ?_
    refine le_trans (b := (u : ℝ)^2803) (le_of_eq (by ring)) ?_
    exact (pow_le_pow_right₀ h.u_one (by decide : 2803 ≤ 3000)).trans he'
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 16))
    (Real.sqrt_nonneg _)).trans ?_
  exact (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 16 * M ^ 2)).trans_eq
    (by field_simp)

theorem Scale.lift_mass [NeZero q] (h : Scale R u k)
    (s : Factors (d * p₀.factorial) q)
    (hi : I ⊆ pad R) (hi' : Set.InjOn (residue q) ↑I)
    (hg : ∀ y ∈ I, ‖g y‖ ≤ ‖f y‖)
    (hc : pairMass (pad R) (Recovery.quad A l c) f s.modulus * (u : ℝ)^980 ≤ M^4)
    (x₀ : Vec q) :
    (∑ z with ∀ p ∈ s.primes, reducePoly A l c d p (red p z) = reducePoly A l c d p (red p x₀),
      ‖liftInput q I g z‖ ^ 2) ≤ (M / (u : ℝ)^245)^2 := by
  rw [liftInput_energy hi']
  refine le_trans (sum_le_sum fun y hy ↦ pow_le_pow_left₀ (norm_nonneg _)
    (hg y (mem_filter.mp hy).1) 2) ?_
  refine h.level_small ((filter_subset _ _).trans hi) ?_ hc
  intro y hy z hz
  refine s.pair_divides (NeZero.pos q) fun p hp ↦ ?_
  exact ((mem_filter.mp hy).2 p hp).trans ((mem_filter.mp hz).2 p hp).symm

/-- Fixed constants in the finite-group estimate. -/
def FiniteBound (p₀ : ℕ) (C : ℝ) : Prop :=
  ∀ {q d L : ℕ} [NeZero q] (S : Finset ℕ) (E : Finset (Vec q))
      (r : Vec q → ZMod q) (P : ∀ p : ℕ, Vec p → ZMod p),
      d = (∏ p ∈ S, p) → q = d * L →
      (∀ p ∈ S, p.Prime ∧ p₀ < p ∧ p.Coprime L) →
      (∀ p ∈ S, IsQuadratic (P p)) →
      (∀ p ∈ S, ∀ x ∈ E, (ZMod.cast (r x) : ZMod p) = P p (red p x)) →
      ∀ (F : Vec q → ℂ) (M : ℝ), 0 ≤ M →
      (∀ x₀ : Vec q, (∑ y with ∀ p ∈ S, P p (red p y) = P p (red p x₀), ‖F y‖ ^ 2) ≤ M ^ 2) →
      (∑ x ∈ E, ‖V F x (r x)‖ ^ 2) ^ 81 ≤ 16 ^ 81 * C ^ S.card *
        ((∑ y, ‖F y‖ ^ 2) ^ 80 * Real.sqrt (∑ y, ‖F y‖ ^ 2) * M)

theorem finite_bound : ∃ (p₀ : ℕ) (C : ℝ), 1 ≤ C ∧ FiniteBound p₀ C :=
  V_polynomial

theorem Scale.poly_block [NeZero q] (h : Scale R u k)
    (s : Factors (d * p₀.factorial) q)
    (hpoly : FiniteBound p₀ C)
    (hC : 1 ≤ C) (hc : C ≤ 2^k) (hu : (16 : ℝ)^81 ≤ u) (hq : q ≤ 2*R)
    (hA : ∀ i j, A i j = A j i) (hn : ∀ x ∈ E, (d : ℤ)*n x = Recovery.quad A l c x)
    (hM : 0 ≤ M) (hf : (∑ y ∈ pad R, ‖f y‖ ^ 2) ≤ M ^ 2)
    (hl : pairMass (pad R) (Recovery.quad A l c) f s.modulus * (u : ℝ)^980 ≤ M^4) :
    BlockBound R q E n f (M ^ 2 / (u : ℝ)^3) := by
  intro X hx hx' I hi hi' g hg
  rw [energy_image hx']
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  refine h.poly_algebra hM (sum_nonneg fun _ _ ↦ sq_nonneg _) (block_norm hi hi' hg hf)
    (pow_nonneg hC₀ _) (h.per_prime s (NeZero.pos _) hq hC₀ hc) hu ?_
  refine hpoly s.primes _ _ (reducePoly A l c d) rfl s.split
    (fun p hp ↦ ⟨(s.good _ hp).1, (s.excludes hp).2.1, (s.good _ hp).2.2⟩)
    (fun _ _ ↦ reducePoly_quadratic hA _ _ _ _) ?_ _ _ (by positivity)
    (h.lift_mass s hi hi' hg hl)
  intro p hp z hz
  obtain ⟨x,hx₀,rfl⟩ := mem_image.mp hz
  rw [radiusMap_apply hx' n hx₀]
  let : Fact p.Prime := ⟨(s.good _ hp).1⟩
  exact reducePoly_selector (s.prime_dvd hp) (s.excludes hp).2.2.1 (hn _ (hx hx₀))

theorem Scale.fixed_block [NeZero q] (h : Scale R u k)
    {r : ℕ} (s : Factors (r * Nat.factorial 2) q)
    (hq : q ≤ 2 * R) (hn : ∀ x ∈ E, n x = r)
    (hf : (∑ y ∈ pad R, ‖f y‖ ^ 2) ≤ M ^ 2) (he : u ^ 3000 ≤ s.modulus) :
    BlockBound R q E n f (M ^ 2 / (u : ℝ)^1400) := by
  intro X hx hx' I hi hi' g hg
  rw [energy_image hx']
  have h3 : (3 : ℝ) ≤ 2 ^ k := by
    have hk : 2 ≤ k := le_trans (by decide) h.order
    exact (show (3 : ℝ) ≤ 2^2 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hk)
  have hs (p : ℕ) (hp : p ∈ s.primes) :
      p.Prime ∧ 2 < p ∧ p.Coprime s.rest ∧ ((r : ℤ) : ZMod p) ≠ 0 := by
    obtain ⟨hp₁,hp₂,hp₃,hp₄⟩ := s.excludes hp
    rw [Int.cast_natCast]
    exact ⟨hp₁,hp₂,hp₄,mt (CharP.cast_eq_zero_iff (ZMod p) p r).mp hp₃⟩
  have H := V_fixed_composite (d := s.modulus) s.primes (r : ℤ) rfl s.split hs (liftInput q I g)
  refine le_trans ?_ (H.trans (h.fixed_algebra (block_norm hi hi' hg hf)
    (h.per_prime s (NeZero.pos _) hq (by norm_num) h3) he))
  refine le_trans (le_of_eq ?_) (sum_le_univ_sum_of_nonneg (s := X.image (residue q))
    (fun x ↦ sq_nonneg ‖V (liftInput q I g) x ((r : ℤ) : ZMod q)‖))
  refine sum_congr rfl fun z hz ↦ ?_
  obtain ⟨x,hxm,rfl⟩ := mem_image.mp hz
  rw [radiusMap_apply hx' n hxm, hn x (hx hxm), Int.cast_natCast]

end Odd4.Levels
