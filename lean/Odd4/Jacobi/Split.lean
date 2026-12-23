module

public import Mathlib.Algebra.Quaternion
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# The projective lines in a split quaternion algebra

For `x² + y² = -1`, send the standard quaternion units `i`, `j` to the matrices
`[[0,1],[-1,0]]` and `[[x,y],[y,-x]]`. In the resulting model the determinant
equals the quaternion norm. Matrices whose columns belong to a fixed line
are stable under multiplication on the right. The product of the adjugate
of one such matrix with any other matrix on that line vanishes.
-/

@[expose] public section

namespace Odd4.Jacobi

open Quaternion

/-- Parameters for the split model over a field of characteristic different from two. -/
structure Split (K : Type) [Field K] where
  x : K
  y : K
  relation : x ^ 2 + y ^ 2 = -1
  two : (2 : K) ≠ 0

namespace Split

variable {K : Type} [Field K]

/-- A matrix, with entries in row order. -/
structure Block (K : Type) where
  a : K
  b : K
  c : K
  d : K

variable (s : Split K)

/-- The matrix of `q` in the split model. -/
def mat (q : ℍ[K]) : Block K :=
  ⟨q.re + s.x * q.imJ + s.y * q.imK,
   q.imI + s.y * q.imJ - s.x * q.imK,
   -q.imI + s.y * q.imJ - s.x * q.imK,
   q.re - s.x * q.imJ - s.y * q.imK⟩

theorem det_mat (q : ℍ[K]) :
    (s.mat q).a * (s.mat q).d - (s.mat q).b * (s.mat q).c = normSq q := by
  simp only [mat, normSq_def']
  linear_combination -(q.imJ ^ 2 + q.imK ^ 2) * s.relation

private theorem eq_zero_of_mat (q : ℍ[K]) (ha : (s.mat q).a = 0) (hb : (s.mat q).b = 0)
    (hc : (s.mat q).c = 0) (hd : (s.mat q).d = 0) : q = 0 := by
  simp only [mat] at ha hb hc hd
  apply Quaternion.ext <;> apply mul_left_cancel₀ s.two
  · change 2 * q.re = 2 * 0
    linear_combination ha + hd
  · change 2 * q.imI = 2 * 0
    linear_combination hb - hc
  · change 2 * q.imJ = 2 * 0
    linear_combination -s.x * (ha - hd) - s.y * (hb + hc) + 2 * q.imJ * s.relation
  · change 2 * q.imK = 2 * 0
    linear_combination -s.y * (ha - hd) + s.x * (hb + hc) + 2 * q.imK * s.relation

private theorem mat_mul (q r : ℍ[K]) :
    s.mat (q * r) =
      ⟨(s.mat q).a * (s.mat r).a + (s.mat q).b * (s.mat r).c,
       (s.mat q).a * (s.mat r).b + (s.mat q).b * (s.mat r).d,
       (s.mat q).c * (s.mat r).a + (s.mat q).d * (s.mat r).c,
       (s.mat q).c * (s.mat r).b + (s.mat q).d * (s.mat r).d⟩ := by
  simp only [mat, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Block.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination -(q.imJ * r.imJ + q.imK * r.imK) * s.relation
  · linear_combination (q.imJ * r.imK - q.imK * r.imJ) * s.relation
  · linear_combination (q.imK * r.imJ - q.imJ * r.imK) * s.relation
  · linear_combination -(q.imJ * r.imJ + q.imK * r.imK) * s.relation

private theorem mat_star (q : ℍ[K]) :
    s.mat (star q) = ⟨(s.mat q).d, -(s.mat q).b, -(s.mat q).c, (s.mat q).a⟩ := by
  simp only [mat, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, Block.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The line at infinity has first coordinate zero.
A finite slope `t` denotes the span of `(1,t)`. -/
def onLine (l : Option K) (q : ℍ[K]) : Prop :=
  match l with
  | none => (s.mat q).a = 0 ∧ (s.mat q).b = 0
  | some t => (s.mat q).c = t * (s.mat q).a ∧ (s.mat q).d = t * (s.mat q).b

theorem onLine_zero (l : Option K) : s.onLine l 0 := by
  cases l <;> simp [onLine, mat]

theorem onLine_norm (l : Option K) (q : ℍ[K]) (hq : s.onLine l q) : normSq q = 0 := by
  rw [← s.det_mat]
  cases l <;> simp only [onLine] at hq <;> rw [hq.1, hq.2] <;> ring

theorem onLine_mul (l : Option K) (q : ℍ[K]) (hq : s.onLine l q) (r : ℍ[K]) :
    s.onLine l (q * r) := by
  cases l <;> simp only [onLine, mat_mul] at hq ⊢ <;> rw [hq.1, hq.2] <;>
    constructor <;> ring

theorem onLine_star_mul (l : Option K) (q r : ℍ[K]) (hq : s.onLine l q) (hr : s.onLine l r) :
    star q * r = 0 := by
  cases l <;> simp only [onLine] at hq hr <;>
    apply s.eq_zero_of_mat <;> rw [mat_mul, mat_star] <;>
    simp only [hq.1, hq.2, hr.1, hr.2] <;> ring

/-- Every line contains the columns of a nonzero split quaternion. -/
theorem onLine_nonzero (l : Option K) : ∃ q : ℍ[K], q ≠ 0 ∧ s.onLine l q := by
  let lift (u v : K) : ℍ[K] := ⟨u, -v, -(s.x * u + s.y * v), -(s.y * u - s.x * v)⟩
  have hlift (u v : K) : s.mat (lift u v) = ⟨2 * u, 0, 2 * v, 0⟩ := by
    simp only [lift, mat, Block.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination -u * s.relation
    · linear_combination -v * s.relation
    · linear_combination -v * s.relation
    · linear_combination u * s.relation
  cases l with
  | none =>
    refine ⟨lift 0 1, ?_, by simp [onLine, hlift]⟩
    intro h
    have h' := congrArg QuaternionAlgebra.imI h
    exact neg_ne_zero.mpr one_ne_zero (show -(1 : K) = 0 from h')
  | some t =>
    refine ⟨lift 1 t, ?_, ?_⟩
    · intro h
      exact one_ne_zero (show (1 : K) = 0 from congrArg QuaternionAlgebra.re h)
    · simp [onLine, hlift, mul_comm]

/-- A nonzero matrix of determinant zero has a unique column line.
The zero matrix, in contrast, contributes to all `p + 1` lines. -/
theorem onLine_unique {q : ℍ[K]} (hq : q ≠ 0) (hn : normSq q = 0) :
    ∃! l, s.onLine l q := by
  have hdet := sub_eq_zero.mp ((s.det_mat q).trans hn)
  by_cases ha : (s.mat q).a = 0
  · by_cases hb : (s.mat q).b = 0
    · refine ⟨none, ⟨ha, hb⟩, ?_⟩
      rintro (_ | t) ht
      · rfl
      · simp only [onLine, ha, hb, mul_zero] at ht
        exact (hq (s.eq_zero_of_mat _ ha hb ht.1 ht.2)).elim
    · have hc : (s.mat q).c = 0 := by
        apply mul_left_cancel₀ hb
        rw [← hdet, ha, zero_mul, mul_zero]
      refine ⟨some ((s.mat q).d / (s.mat q).b), ?_, ?_⟩
      · simp [onLine, ha, hc, hb]
      · rintro (_ | t) ht
        · exact (hb ht.2).elim
        · exact congrArg some ((eq_div_iff hb).mpr ht.2.symm)
  · let t : K := (s.mat q).c / (s.mat q).a
    have hta : t * (s.mat q).a = (s.mat q).c := div_mul_cancel₀ _ ha
    have htb : t * (s.mat q).b = (s.mat q).d := by
      apply mul_left_cancel₀ ha
      rw [hdet, ← mul_assoc, mul_comm _ t, hta, mul_comm]
    refine ⟨some t, ⟨hta.symm, htb.symm⟩, ?_⟩
    rintro (_ | u) hu
    · exact (ha hu.1).elim
    · exact congrArg some ((eq_div_iff ha).mpr hu.1.symm)

theorem exists_zmod {p : ℕ} [hprime : Fact p.Prime] (hodd : ¬ 2 ∣ p) :
    Nonempty (Split (ZMod p)) := by
  obtain ⟨x, y, hxy⟩ := ZMod.sq_add_sq p (-1)
  refine ⟨⟨x, y, hxy, ?_⟩⟩
  intro h
  have hd : p ∣ 2 := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa using h
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
  · exact hprime.out.ne_one h
  · exact hodd (h ▸ dvd_refl _)

end Split
end Odd4.Jacobi
