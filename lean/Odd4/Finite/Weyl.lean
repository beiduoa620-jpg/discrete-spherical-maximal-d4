module

public import Odd4.Finite.Quadratic
public import Odd4.Finite.Domination

/-!
# Covariance and scalar ambiguity of the finite Weyl operators

The parameter z=(v,ξ,σ) specifies translation by v and modulation by ξ
with midpoint phase σ. Commuting with these operators forces any matrix
to be scalar. It follows that the absolute value of every seminorm on
unitaries depends only on the induced action on z.
-/

@[expose] public section

noncomputable section

namespace Odd4.Finite.Phase

open Finset ZMod

variable {p : ℕ} [Fact p.Prime]

def phase (z : Space p) (x : Vec p) : ZMod p :=
  z.2.2 + dotProduct z.2.1 (x - (2 : ZMod p)⁻¹ • z.1)

def weyl (z : Space p) : Op (Vec p) :=
  Matrix.of fun x y ↦ if x = y + z.1 then stdAddChar (phase z x) else 0

theorem mul_weyl (A : Op (Vec p)) (z : Space p) (x y : Vec p) :
    (A * weyl z) x y = A x (y + z.1) * stdAddChar (phase z (y + z.1)) := by
  simp only [Matrix.mul_apply, weyl, Matrix.of_apply, mul_ite, mul_zero, sum_ite_eq',
    mem_univ, ite_true]

theorem weyl_mul (A : Op (Vec p)) (z : Space p) (x y : Vec p) :
    (weyl z * A) x y = stdAddChar (phase z x) * A (x - z.1) y := by
  have h (u : Vec p) : x = u + z.1 ↔ x - z.1 = u := sub_eq_iff_eq_add.symm
  simp only [Matrix.mul_apply, weyl, Matrix.of_apply, ite_mul, zero_mul, h, sum_ite_eq,
    mem_univ, ite_true]

theorem commuting_scalar (A : Op (Vec p)) (h : ∀ z, A * weyl z = weyl z * A) :
    A = A 0 0 • (1 : Op (Vec p)) := by
  have he (z : Space p) (x y : Vec p) :
      A x (y + z.1) * stdAddChar (phase z (y + z.1)) =
        stdAddChar (phase z x) * A (x - z.1) y := by
    rw [← mul_weyl, h, weyl_mul]
  ext x y
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases hxy : x = y
  · subst y
    have hh := he (x,0,0) x 0
    simpa [phase] using hh
  · rw [ite_eq_right hxy, mul_zero]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    have hh := he (0, Pi.single i 1, 0) x y
    simp only [phase, add_zero, sub_zero, smul_zero, zero_add, single_one_dotProduct] at hh
    by_contra hn
    rw [mul_comm (stdAddChar (x i))] at hh
    exact hi (ZMod.injective_stdAddChar (mul_left_cancel₀ hn hh).symm)

/-- Intertwining form of (11.4), without a choice of scalar normalization. -/
def Covariant (U : Op (Vec p)) (D : End p) : Prop :=
  ∀ z, U * weyl z = weyl (D z) * U

namespace Covariant

variable {U V : Op (Vec p)} {D E : End p}

theorem one (p : ℕ) [Fact p.Prime] : Covariant (1 : Op (Vec p)) 1 := by
  intro z
  rw [one_apply_eq_self (F := End p), one_mul, mul_one]

theorem mul (h : Covariant U D) (h' : Covariant V E) : Covariant (U * V) (D * E) := by
  intro z
  rw [mul_assoc, h', ← mul_assoc, h, mul_assoc, mul_apply_eq_comp D E]

theorem move (h : Covariant U D) (hu : U ∈ unitary (Op (Vec p))) (z : Space p) :
    star U * weyl (D z) = weyl z * star U := by
  calc
    _ = star U * (weyl (D z) * U) * star U := by
      rw [mul_assoc, mul_assoc, Unitary.mul_star_self_of_mem hu, mul_one]
    _ = _ := by rw [← h, ← mul_assoc, Unitary.star_mul_self_of_mem hu, one_mul]

theorem adjoint (h : Covariant U D) (hu : U ∈ unitary (Op (Vec p))) (he : D * E = 1) :
    Covariant (star U) E := by
  intro z
  have hde : D (E z) = z := by rw [← mul_apply_eq_comp D E, he, one_apply_eq_self (F := End p)]
  simpa only [hde] using h.move hu (E z)

theorem scalar (h : Covariant U D) (h' : Covariant V D)
    (hu : U ∈ unitary (Op (Vec p))) (hv : V ∈ unitary (Op (Vec p))) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ U = c • V := by
  let A := star V * U
  have ha : A ∈ unitary (Op (Vec p)) := (unitary _).mul_mem (Unitary.star_mem hv) hu
  have e : A = A 0 0 • (1 : Op (Vec p)) := by
    apply commuting_scalar
    intro z
    unfold A
    rw [mul_assoc, h, ← mul_assoc, h'.move hv, mul_assoc]
  let c := A 0 0
  have hc : c * star c = 1 := by
    have hh := Unitary.mul_star_self_of_mem ha
    rw [e, star_smul, star_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one] at hh
    have hvv := congrArg (fun T : Op (Vec p) ↦ T 0 0) hh
    simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using hvv
  refine ⟨c, ?_, ?_⟩
  · have hn := congrArg norm hc
    rw [norm_mul, norm_star, norm_one, ← sq] at hn
    exact (sq_eq_one_iff.mp hn).resolve_right (ne_of_gt (by
      exact lt_of_lt_of_le (by norm_num) (norm_nonneg c)))
  · calc
      U = V * A := by
        unfold A
        rw [← mul_assoc, Unitary.mul_star_self_of_mem hv, one_mul]
      _ = c • V := by rw [e, Matrix.mul_smul, mul_one]

theorem seminorm (h : Covariant U D) (h' : Covariant V D)
    (hu : U ∈ unitary (Op (Vec p))) (hv : V ∈ unitary (Op (Vec p)))
    (H : Seminorm ℂ (Op (Vec p))) : H U = H V := by
  obtain ⟨c,hc,he⟩ := h.scalar h' hu hv
  rw [he, map_smul_eq_mul, hc, one_mul]

end Covariant

end Odd4.Finite.Phase
