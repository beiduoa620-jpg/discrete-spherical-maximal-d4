module

public import Mathlib.Algebra.Quaternion
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Integral quaternions for the four-square count

At an odd prime the norm form splits. Each projective line in the split
model will give one family of representations of `p * n`. To produce a
generator of norm `p` in a prescribed family, we will use descent inside
the integral quaternions. Here we prove the rounding estimates for this
descent, including the boundary where all four coordinates are half-integral.
-/

@[expose] public section

namespace Odd4.Jacobi

open Quaternion

/-- Coordinatewise reduction of the integral quaternion ring modulo `m`. -/
def reduce (m : ℕ) : ℍ[ℤ] →+* ℍ[ZMod m] where
  toFun q := ⟨q.re, q.imI, q.imJ, q.imK⟩
  map_zero' := by apply Quaternion.ext <;> simp
  map_one' := by apply Quaternion.ext <;> simp
  map_add' a b := by apply Quaternion.ext <;> simp
  map_mul' a b := by apply Quaternion.ext <;> simp [sub_eq_add_neg]

theorem reduce_star (m : ℕ) (q : ℍ[ℤ]) :
    reduce m (star q) = star (reduce m q) := by
  apply Quaternion.ext <;> simp [reduce]

theorem reduce_normSq (m : ℕ) (q : ℍ[ℤ]) :
    normSq (reduce m q) = ((normSq q : ℤ) : ZMod m) := by
  simp [reduce, normSq_def']

theorem reduce_eq_zero {m : ℕ} {q : ℍ[ℤ]} :
    reduce m q = 0 ↔ ∃ y : ℍ[ℤ], q = (m : ℤ) • y := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd q.re m).mp
      (congrArg QuaternionAlgebra.re h)
    obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd q.imI m).mp
      (congrArg QuaternionAlgebra.imI h)
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd q.imJ m).mp
      (congrArg QuaternionAlgebra.imJ h)
    obtain ⟨d, hd⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd q.imK m).mp
      (congrArg QuaternionAlgebra.imK h)
    exact ⟨⟨a,b,c,d⟩, Quaternion.ext _ _ ha hb hc hd⟩
  · rintro ⟨y, rfl⟩
    apply Quaternion.ext <;> simp [reduce]

/-- Lift all four coordinates using representatives in `[-m/2,m/2]`. -/
def centered {m : ℕ} [NeZero m] (q : ℍ[ZMod m]) : ℍ[ℤ] :=
  ⟨q.re.valMinAbs, q.imI.valMinAbs, q.imJ.valMinAbs, q.imK.valMinAbs⟩

@[simp] theorem reduce_centered {m : ℕ} [NeZero m] (q : ℍ[ZMod m]) :
    reduce m (centered q) = q := by
  apply Quaternion.ext <;> simp [reduce, centered]

private theorem four_sq_le {m : ℕ} [NeZero m] (x : ZMod m) :
    4 * x.valMinAbs ^ 2 ≤ (m : ℤ) ^ 2 := by
  have hx : (2 : ℤ) * |x.valMinAbs| ≤ (m : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (Nat.mul_le_mul_left 2 x.natAbs_valMinAbs_le).trans (Nat.mul_div_le m 2)
  rw [show (4 : ℤ) * x.valMinAbs ^ 2 = (2 * x.valMinAbs) ^ 2 by ring, sq_le_sq]
  simpa [abs_mul] using hx

private theorem four_sq_lt {m : ℕ} [NeZero m] (hm : ¬ 2 ∣ m) (x : ZMod m) :
    4 * x.valMinAbs ^ 2 < (m : ℤ) ^ 2 := by
  have hx : (2 : ℤ) * |x.valMinAbs| < (m : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (Nat.mul_le_mul_left 2 x.natAbs_valMinAbs_le).trans_lt
      (Nat.mul_div_lt_iff_not_dvd.mpr hm)
  rw [show (4 : ℤ) * x.valMinAbs ^ 2 = (2 * x.valMinAbs) ^ 2 by ring, sq_lt_sq]
  simpa [abs_mul] using hx

theorem normSq_centered_lt {m : ℕ} [NeZero m] (hm : ¬ 2 ∣ m) (q : ℍ[ZMod m]) :
    normSq (centered q) < (m : ℤ) ^ 2 := by
  simp only [normSq_def', centered]
  linarith [four_sq_lt hm q.re, four_sq_lt hm q.imI, four_sq_lt hm q.imJ, four_sq_lt hm q.imK]

private theorem dvd_twice_of_four_sq {m x : ℤ} (hx : 4 * x ^ 2 = m ^ 2) :
    m ∣ 2 * x := by
  have h : (2 * x) ^ 2 = m ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h <;> simp [h]

/-- If the remainder attains the upper bound, all four coordinates
are at an endpoint. In particular twice the scalar product with any
integral quaternion is divisible by the modulus. -/
private theorem boundary_dvd {m : ℕ} [NeZero m] {q : ℍ[ZMod m]}
    (h : (m : ℤ) ^ 2 ≤ normSq (centered q)) (y : ℍ[ℤ]) :
    (m : ℤ) ^ 2 ∣ normSq (centered q + (m : ℤ) • y) := by
  have ha := four_sq_le q.re
  have hb := four_sq_le q.imI
  have hc := four_sq_le q.imJ
  have hd := four_sq_le q.imK
  have heq : normSq (centered q) = (m : ℤ) ^ 2 := by
    apply le_antisymm _ h
    simp only [normSq_def', centered]
    linarith
  simp only [normSq_def', centered] at h
  have hprod : (m : ℤ) ∣ 2 * (centered q * star y).re := by
    obtain ⟨a, h₁⟩ := dvd_twice_of_four_sq
      (show 4 * q.re.valMinAbs ^ 2 = (m : ℤ) ^ 2 by linarith)
    obtain ⟨b, h₂⟩ := dvd_twice_of_four_sq
      (show 4 * q.imI.valMinAbs ^ 2 = (m : ℤ) ^ 2 by linarith)
    obtain ⟨c, h₃⟩ := dvd_twice_of_four_sq
      (show 4 * q.imJ.valMinAbs ^ 2 = (m : ℤ) ^ 2 by linarith)
    obtain ⟨d, h₄⟩ := dvd_twice_of_four_sq
      (show 4 * q.imK.valMinAbs ^ 2 = (m : ℤ) ^ 2 by linarith)
    use a * y.re + b * y.imI + c * y.imJ + d * y.imK
    rw [Quaternion.re_mul]
    simp only [centered, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star]
    linear_combination y.re * h₁ + y.imI * h₂ + y.imJ * h₃ + y.imK * h₄
  obtain ⟨a, ha⟩ := hprod
  use 1 + normSq y + a
  rw [normSq_add, heq, normSq_smul, Quaternion.star_smul, mul_smul_comm,
    Quaternion.re_smul, smul_eq_mul]
  linear_combination (m : ℤ) * ha

/-- For a norm not divisible by `m²`, the centered representative has
strictly positive norm strictly smaller than `m²`. The two excluded
endpoints are essential for descent. -/
theorem centered_decomposition {m : ℕ} [NeZero m] {q : ℍ[ℤ]}
    (h : ¬ (m : ℤ) ^ 2 ∣ normSq q) :
    ∃ r y : ℍ[ℤ], q = r + (m : ℤ) • y ∧ 0 < normSq r ∧ normSq r < (m : ℤ) ^ 2 := by
  let r := centered (reduce m q)
  obtain ⟨y, hy⟩ := reduce_eq_zero.mp (show reduce m (q - r) = 0 by simp [r])
  have hq : q = r + (m : ℤ) • y := by rw [← hy, add_sub_cancel]
  refine ⟨r, y, hq, lt_of_le_of_ne normSq_nonneg ?_, ?_⟩
  · intro heq
    have hr := normSq_eq_zero.mp heq.symm
    apply h
    rw [hq, hr, zero_add, normSq_smul]
    exact dvd_mul_right _ _
  · by_contra! hge
    apply h
    rw [hq]
    exact boundary_dvd hge y

theorem reduce_prime (p : ℕ) : reduce p (p : ℍ[ℤ]) = 0 := by
  rw [map_natCast, ← Quaternion.coe_natCast, ZMod.natCast_self, Quaternion.coe_zero]

/-- If `N(q) = mp` and `q = r + my`, then `s = p - q yᵀ` satisfies
`ms = q rᵀ`, with `ᵀ` denoting quaternion conjugation. Thus `s` is integral
and its reduction modulo `p` is still a right multiple of that of `q`. -/
theorem descent_step {m p : ℕ} (hm : 0 < m) {q : ℍ[ℤ]}
    (hq : normSq q = (m : ℤ) * p) (hnd : ¬ (m : ℤ) ^ 2 ∣ normSq q)
    (hp : 0 < p) :
    ∃ (s : ℍ[ℤ]) (u : ℍ[ZMod p]), reduce p s = reduce p q * u ∧
      0 < normSq s ∧ normSq s < normSq q := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨r, y, hr, hr₀, hrm⟩ := centered_decomposition hnd
  let s : ℍ[ℤ] := p - q * star y
  have hmul : (m : ℤ) • s = q * star r := by
    have hr' : r = q - (m : ℤ) • y := by rw [hr, add_sub_cancel_right]
    rw [hr', star_sub, mul_sub, self_mul_star, hq, Quaternion.coe_mul, Quaternion.star_smul,
      mul_smul_comm, Quaternion.coe_mul_eq_smul, Quaternion.coe_natCast]
    exact smul_sub _ _ _
  have heq := congrArg normSq hmul
  rw [normSq_smul, map_mul, normSq_star] at heq
  have hq₀ : 0 < normSq q := by rw [hq]; positivity
  have hm₀ : 0 < (m : ℤ) ^ 2 := by positivity
  refine ⟨s, -reduce p (star y), ?_, ?_, ?_⟩
  · unfold s
    rw [map_sub, reduce_prime, zero_sub, map_mul, mul_neg]
  · apply pos_of_mul_pos_right _ hm₀.le
    rw [heq]
    exact mul_pos hq₀ hr₀
  · apply lt_of_mul_lt_mul_left _ hm₀.le
    rw [heq, mul_comm _ (normSq q)]
    exact mul_lt_mul_of_pos_left hrm hq₀

/-- A nonzero right ideal consisting of elements of norm zero modulo
an odd prime `p` contains the reduction of an integral quaternion of norm `p`.
Only stability under multiplication on the right is needed in this form. -/
theorem exists_norm_prime {p : ℕ} [hprime : Fact p.Prime] (hodd : ¬ 2 ∣ p)
    (L : ℍ[ZMod p] → Prop) (hL : ∃ x, x ≠ 0 ∧ L x)
    (hN : ∀ x, L x → normSq x = 0) (hmul : ∀ x, L x → ∀ y, L (x * y)) :
    ∃ q : ℍ[ℤ], normSq q = p ∧ L (reduce p q) := by
  classical
  -- Minimize the positive integral norm inside the preimage of L.
  obtain ⟨x, hx, hxL⟩ := hL
  have hx₀ : 0 < normSq (centered x) := by
    refine lt_of_le_of_ne normSq_nonneg ?_
    intro h
    have h' := congrArg (reduce p) (normSq_eq_zero.mp h.symm)
    exact hx (by simpa using h')
  have hex : ∃ k : ℕ, 0 < k ∧ (k : ℤ) < (p : ℤ) ^ 2 ∧
      ∃ q : ℍ[ℤ], normSq q = (k : ℤ) ∧ L (reduce p q) := by
    refine ⟨(normSq (centered x)).toNat, by omega, ?_, centered x, ?_, ?_⟩
    · rw [Int.toNat_of_nonneg hx₀.le]
      exact normSq_centered_lt hodd x
    · rw [Int.toNat_of_nonneg hx₀.le]
    · simpa using hxL
  obtain ⟨k, ⟨hk₀, hk₂, q, hq, hqL⟩, hmin⟩ := Nat.findX hex
  -- The minimal norm is mp with 0 < m < p.
  have hkd : p ∣ k := by
    rw [← Int.natCast_dvd_natCast, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      ← hq, ← reduce_normSq]
    exact hN _ hqL
  obtain ⟨m, hkm⟩ := hkd
  rw [mul_comm] at hkm
  have hm₀ : 0 < m := Nat.pos_of_mul_pos_right (hkm ▸ hk₀)
  have hmp : m < p := by
    apply Nat.lt_of_mul_lt_mul_right (a := p)
    rw [← hkm]
    exact_mod_cast (show (k : ℤ) < (p : ℤ) * p by rw [← sq]; exact hk₂)
  rcases (Nat.one_le_iff_ne_zero.mpr hm₀.ne').eq_or_lt with h | h
  · exact ⟨q, by rw [hq, hkm, ← h, one_mul], hqL⟩
  -- For m > 1, m² cannot divide mp. Rounding gives a smaller positive norm.
  have hq' : normSq q = (m : ℤ) * p := by rw [hq, hkm, Nat.cast_mul]
  have hnd : ¬ (m : ℤ) ^ 2 ∣ normSq q := by
    rw [hq', sq, mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hm₀.ne'),
      Int.natCast_dvd_natCast]
    intro hd
    exact (hprime.out.eq_one_or_self_of_dvd m hd).elim h.ne' hmp.ne
  obtain ⟨s, u, hsu, hs₀, hsq⟩ := descent_step hm₀ hq' hnd hprime.out.pos
  rw [hq] at hsq
  exfalso
  apply hmin (normSq s).toNat (by omega)
  refine ⟨by omega, ?_, s, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg hs₀.le]
    exact hsq.trans hk₂
  · rw [Int.toNat_of_nonneg hs₀.le]
  · rw [hsu]
    exact hmul _ hqL _

end Odd4.Jacobi
