module

public import Odd4.Low.Packet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The mass of a dyadic interval of orders

The sum over the dependent pairs `(s, γ)`, where `γ` has exact order `s`,
is bounded by a single count of nearby primitive lattice vectors. This
keeps the contribution of the constant term independent of the band length.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset Odd4.Finite

abbrev BandIndex (I : Finset ℕ) := (s : I) × Exact s.val

variable {N S R : ℕ} [NeZero N] {I : Finset ℕ}

theorem band_centered_inj (I : Finset ℕ) [∀ s : I, NeZero s.val] (ξ : RealVec) :
    Function.Injective (fun p : BandIndex I => centered ξ p.2.val) := by
  rintro ⟨s, a⟩ ⟨t, b⟩ he
  have hst : s = t := Subtype.ext (congrArg Prod.fst he)
  subst t
  have hab : a = b := Subtype.ext ((centered_inj ξ) he)
  rw [hab]

/-- Summation over several orders of a common type of frequency weight. -/
theorem sum_mass_family (I : Finset ℕ) [∀ s : I, NeZero s.val]
    (m : (s : I) → Exact s.val → Vec N → ℂ) (f : Vec N → ℂ)
    {C : ℝ} (hc : ∀ ξ, ∑ p : BandIndex I, ‖m p.1 p.2 ξ‖ ≤ C) :
    ∑ s : I, mass (m s) f ≤ C * ∑ x, ‖f x‖ ^ 2 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  simp only [mass, ← sum_div]
  rw [div_le_iff₀ (by positivity), mul_comm _ ((N : ℝ) ^ 4), mul_left_comm _ C,
    ← ft_energy f, sum_comm, mul_sum]
  refine sum_le_sum fun ξ _ => ?_
  rw [← sum_mul]
  have h := hc ξ
  rw [Fintype.sum_sigma] at h
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

theorem sum_orderMult_band (I : Finset ℕ) [∀ s : I, NeZero s.val]
    (hI : ∀ s ∈ I, S ≤ s ∧ s < 2 * S)
    (hS : 0 < S) (hR : 64 ≤ R) (t : ℤ) (hT : S * time t ≤ R) (ξ : Vec N) :
    ∑ p : BandIndex I, ‖orderMult R t p.1.val N p.2 ξ‖ ≤
      2 * (1 + 556875 * (S : ℝ) ^ 2 / (R / time t)) * (multCost * gain t) := by
  have hs : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have ht := time_pos t
  have ht' : time t ≤ R := (le_mul_of_one_le_left ht.le hs).trans hT
  have hL : 0 < R / time t := div_pos (ht.trans_le ht') ht
  have hSL : (S : ℝ) ≤ 2 * (R / time t) :=
    ((le_div_iff₀ ht).mpr hT).trans (le_mul_of_one_le_left hL.le (by norm_num))
  let η (p : BandIndex I) := frequency p.2.val - frequency ξ
  let d (p : BandIndex I) := R / time t * maxDist (η p)
  refine sum_primitive_weight (P := univ) (ξ := frequency ξ)
    (fun p : BandIndex I => centered (frequency ξ) p.2.val) d
    (fun p => ‖orderMult R t p.1.val N p.2 ξ‖) hS hL hSL
    (mul_nonneg multCost_pos.le (gain_pos t).le) (band_centered_inj I _).injOn ?_
    (fun p _ => exact_primitive _ p.2) (fun p _ => mul_nonneg hL.le (maxDist_nonneg _))
    (fun p _ => W4_short_six hR ht' (η p))
  intro p _
  obtain ⟨hs₁, hs₂⟩ := hI p.1.val p.1.property
  refine ⟨hs₁, hs₂, ?_⟩
  dsimp only [d]
  rw [mul_div_cancel_left₀ _ hL.ne']
  exact centered_near _ _

theorem orderMass_band (hI : ∀ s ∈ I, S ≤ s ∧ s < 2 * S)
    (hS : 0 < S) (hR : 64 ≤ R) (t : ℤ) (hT : S * time t ≤ R) (f : Vec N → ℂ) :
    ∑ s ∈ I, orderMass R t s f ≤
      2 * (1 + 556875 * (S : ℝ) ^ 2 / (R / time t)) * (multCost * gain t) *
        ∑ x, ‖f x‖ ^ 2 := by
  have : ∀ s : I, NeZero s.val := fun s => ⟨(hS.trans_le (hI _ s.property).1).ne'⟩
  have he : (∑ s ∈ I, orderMass R t s f) =
      ∑ s : I, mass (orderMult R t s.val N) f := by
    rw [← sum_attach]
    exact sum_congr rfl fun s _ => orderMass_eq R t s.val f
  rw [he]
  exact sum_mass_family I (fun s => orderMult R t s.val N) f
    (sum_orderMult_band I hI hS hR t hT)

end Odd4.Low
