module

public import Odd4.Levels.Pairs
public import Odd4.Finite.Polynomial
public import Odd4.Large.Blocks

/-!
# Arithmetic of the integer quadratic on a block

At every selected prime p the common denominator d is invertible. The reduced
quadratic therefore prescribes the chosen radius, and equal reduced values
force the full chosen modulus to divide the integer difference. This holds
even when some of the reduced polynomials are constant.
-/

@[expose] public section

noncomputable section

namespace Odd4.Levels

open Finset Odd4.Large Odd4.Finite

variable {R B d p q D p₀ : ℕ} {A : Fin 4 → Point} {l : Point} {c : ℤ}

theorem quad_height (hB : B ≤ R)
    (hA : ∀ i j, |A i j| ≤ (B : ℤ)) (hl : ∀ i, |l i| ≤ (R : ℤ)*B)
    (hc : |c| ≤ (R : ℤ)^2 * B) {x : Point} (hx : x ∈ pad R) :
    |Recovery.quad A l c x| ≤ 273 * (R : ℤ)^3 := by
  have hbr : (B : ℤ) ≤ R := by exact_mod_cast hB
  have hx' (i : Fin 4) : |x i| ≤ 4 * (R : ℤ) := by
    have := mem_pad.mp hx i
    rw [abs_le]
    omega
  have h₁ : |∑ i, ∑ j, A i j * x i * x j| ≤ 256 * (R : ℤ)^3 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (b := ∑ _i : Fin 4, ∑ _j : Fin 4, (R : ℤ) * (4*R) * (4*R)) ?_ ?_
    · refine sum_le_sum fun i _ ↦ (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul ((hA i j).trans hbr) (hx' i) (abs_nonneg _)
        (by positivity)) (hx' j) (abs_nonneg _) (by positivity)
    · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      exact le_of_eq (by ring)
  have h₂ : |∑ i, l i * x i| ≤ 16 * (R : ℤ)^3 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (b := ∑ _i : Fin 4, (R : ℤ) * R * (4*R)) ?_ ?_
    · refine sum_le_sum fun i _ ↦ ?_
      rw [abs_mul]
      exact mul_le_mul ((hl i).trans (mul_le_mul_of_nonneg_left hbr (by positivity)))
        (hx' i) (abs_nonneg _) (by positivity)
    · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      exact le_of_eq (by ring)
  have h₃ := hc.trans (mul_le_mul_of_nonneg_left hbr (sq_nonneg (R : ℤ)))
  unfold Recovery.quad
  refine (abs_add_le _ _).trans ?_
  exact (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq (by ring)

theorem quad_diff_bound (hr : 546 ≤ R) (hB : B ≤ R)
    (hA : ∀ i j, |A i j| ≤ (B : ℤ)) (hl : ∀ i, |l i| ≤ (R : ℤ)*B)
    (hc : |c| ≤ (R : ℤ)^2 * B) :
    ∀ y ∈ pad R, ∀ z ∈ pad R,
      (Recovery.quad A l c y - Recovery.quad A l c z).natAbs ≤ R^10 := by
  intro y hy z hz
  have he := (abs_sub _ _).trans (add_le_add (quad_height hB hA hl hc hy)
    (quad_height hB hA hl hc hz))
  have h₁ : (Recovery.quad A l c y - Recovery.quad A l c z).natAbs ≤ 546 * R^3 := by
    rw [← Int.ofNat_le, Int.natCast_natAbs]
    exact he.trans_eq (by push_cast; ring)
  exact h₁.trans ((Nat.mul_le_mul_right _ hr).trans
    ((pow_succ' R 3).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide))))

def reducePoly (A : Fin 4 → Point) (l : Point) (c : ℤ) (d p : ℕ) (x : Vec p) : ZMod p :=
  (d : ZMod p)⁻¹ * ((∑ i, ∑ j, (A i j : ZMod p) * x i * x j) +
    (∑ i, (l i : ZMod p) * x i) + (c : ZMod p))

theorem reducePoly_quadratic (hs : ∀ i j, A i j = A j i) (l : Point) (c : ℤ) (d p : ℕ) :
    IsQuadratic (reducePoly A l c d p) := by
  refine ⟨fun i j ↦ (d : ZMod p)⁻¹ * A i j, fun i ↦ (d : ZMod p)⁻¹ * l i,
    (d : ZMod p)⁻¹ * c, fun i j ↦ by simp only [hs i j], fun x ↦ ?_⟩
  simp only [reducePoly, mul_add, mul_sum, mul_assoc]

theorem reducePoly_residue (A : Fin 4 → Point) (l : Point) (c : ℤ) (d : ℕ)
    (hp : p ∣ q) (x : Point) :
    reducePoly A l c d p (red p (residue q x)) =
      (d : ZMod p)⁻¹ * (Recovery.quad A l c x : ZMod p) := by
  rw [red_residue hp]
  simp only [reducePoly, Recovery.quad, residue, Int.cast_add, Int.cast_sum, Int.cast_mul]

theorem reducePoly_selector [Fact p.Prime] (hp : p ∣ q) (hd : ¬ p ∣ d)
    {x : Point} {n : ℕ} (he : (d : ℤ) * n = Recovery.quad A l c x) :
    (ZMod.cast (n : ZMod q) : ZMod p) = reducePoly A l c d p (red p (residue q x)) := by
  have hd' : (d : ZMod p) ≠ 0 := mt (CharP.cast_eq_zero_iff (ZMod p) p d).mp hd
  rw [ZMod.cast_natCast hp, reducePoly_residue A l c d hp, ← he,
    Int.cast_mul, Int.cast_natCast, Int.cast_natCast, inv_mul_cancel_left₀ hd']

theorem Factors.excludes (s : Factors (d * p₀.factorial) q) (hp : p ∈ s.primes) :
    p.Prime ∧ p₀ < p ∧ ¬ p ∣ d ∧ p.Coprime s.rest := by
  obtain ⟨h₁,h₂,h₃⟩ := s.good p hp
  exact ⟨h₁, lt_of_not_ge (fun h ↦ h₂ (dvd_mul_of_dvd_right (Nat.dvd_factorial h₁.pos h) _)),
    (fun h ↦ h₂ (dvd_mul_of_dvd_left h _)), h₃⟩

theorem Factors.pair_divides (s : Factors (d * p₀.factorial) q) (hq : 0 < q)
    {x y : Point}
    (h : ∀ p ∈ s.primes, reducePoly A l c d p (red p (residue q x)) =
      reducePoly A l c d p (red p (residue q y))) :
    s.modulus ∣ (Recovery.quad A l c x - Recovery.quad A l c y).natAbs := by
  let : NeZero s.modulus := ⟨(Nat.pos_of_dvd_of_pos s.modulus_dvd hq).ne'⟩
  rw [← Int.natCast_dvd, ← CharP.intCast_eq_zero_iff (ZMod s.modulus)]
  refine prime_ext (d := s.modulus) s.primes rfl (fun p hp ↦ (s.good p hp).1) fun p hp ↦ ?_
  have hpd : p ∣ s.modulus := dvd_prod_of_mem _ hp
  obtain ⟨h₁,_,h₂,_⟩ := s.excludes hp
  let : Fact p.Prime := ⟨h₁⟩
  have hne : (d : ZMod p) ≠ 0 := mt (CharP.cast_eq_zero_iff (ZMod p) p d).mp h₂
  have he := h p hp
  rw [reducePoly_residue A l c d (s.prime_dvd hp), reducePoly_residue A l c d (s.prime_dvd hp)] at he
  rw [ZMod.cast_intCast hpd, Int.cast_sub, ZMod.cast_zero, sub_eq_zero]
  exact mul_left_cancel₀ (inv_ne_zero hne) he

end Odd4.Levels
