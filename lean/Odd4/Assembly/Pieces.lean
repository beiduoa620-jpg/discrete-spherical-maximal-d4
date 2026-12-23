module

public import Odd4.Assembly.Remainder
public import Odd4.Direction.Peel
public import Odd4.Direction.Estimate
public import Odd4.Geometry
public import Odd4.Levels

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Assembly

/-!
# Uniformity in the height of the recovered polynomial

The geometric bound and the estimate for the finite operators each
hold as soon as R exceeds a fixed power of the height B. We specialize
them at the same B before using the decomposition of the centres.
-/

open Filter Odd4.Recovery Odd4.Sieve Odd4.Direction Odd4.Low Odd4.Large

def SmallPieces (R B : ℕ) : Prop :=
  ∀ (E : Finset Point) (n : Point → ℕ),
    (∀ x ∈ E, InBox R x) →
    (∀ x ∈ E, Admissible (n x) ∧ R ^ 2 ≤ n x ∧ n x ≤ 4 * R ^ 2) →
    Fits R B E n → ∀ (F : Point → ℝ) (M : ℝ),
    0 < M → (∀ y, 0 ≤ F y) → (∑ y ∈ pad R, F y ^ 2) ≤ M ^ 2 →
    (∀ x ∈ E, avgR (n x) F x ≤ cap R M) →
    ∑ x ∈ E, remainder R n F M x ^ 2 ≤ 4 * (M ^ 2 / (R : ℝ) ^ (1/3000 : ℝ))

theorem eventually_pieces {A : ℝ} (hW : WeightLaws Delta.weights A) (C : ℕ) :
    ∀ᶠ R : ℕ in atTop, SmallPieces R (H R ^ C) := by
  obtain ⟨c₁,r₁,geom⟩ := Geometry.geometry
  obtain ⟨c₂,r₂,levels⟩ := Levels.estimate hW
  filter_upwards [eventually_regular,eventually_ge_atTop r₁,eventually_ge_atTop r₂,
    H_power_le (C*c₁),H_power_le (C*c₂)] with R h hr₁ hr₂ h₁ h₂
  rw [pow_mul] at h₁ h₂
  have hb : 1 ≤ H R ^ C := Nat.one_le_pow _ _ (le_trans (by decide) h.H_ge)
  intro E n hE hn hfit F M hM hF hf hc
  obtain ⟨A',l,c,d,hd,hdB,hs,hA,hl,hc',he⟩ := hfit
  have main := levels R _ hr₂ hb h₂ E n hE hn A' l c d hd hdB hs hA hl hc' he
  by_cases hnc : A' ≠ 0 ∨ l ≠ 0
  · obtain ⟨a,ha,hlevel,hsp⟩ := geom R _ hr₁ hb h₁ E n hE
      (fun x hx => (hn x hx).2) A' l c d hd hdB hs hA hl hc' he hnc
    apply nonconstant_piece h.big hn hM hF hf hc ha hsp
    exact main _ M hM.le (energy_complex (low_bounds hF) hf)
      (fun _ => low_level h.pos hM.le hF hlevel)
  · have hmain := main (toC F) M hM.le (energy_complex (fun y => ⟨hF y,le_rfl⟩) hf)
      (fun he => (hnc he).elim)
    refine (le_trans ?_ hmain).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
    exact sum_le_sum (fun x hx => pow_le_pow_left₀ (remainder_nonneg ..)
      (remainder_le_T h.big (hn x hx).2.2 hF) 2)

structure Ready (A : ℝ) (R B : ℕ) : Prop where
  reg : Regular R
  recover : RecoverAt R B
  pieces : SmallPieces R B
  absorb : (B : ℝ) * (J R : ℝ) ^ 2 ≤ (R : ℝ) ^ (1/3000 : ℝ)
  sparse : (B : ℝ) * ((3 * (J R : ℝ)) ^ 2 * denominatorCost A ^ 2) ≤
    (R : ℝ) ^ (1/5 : ℝ)

theorem tendsto_height : Tendsto (fun R => (H R : ℝ)) atTop atTop := by
  have h : Tendsto H atTop atTop :=
    tendsto_atTop_mono (fun R => (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      (H_lower R)) tendsto_J
  exact tendsto_natCast_atTop_atTop.comp h

theorem pow_tiny (m : ℕ) :
    ∀ᶠ R : ℕ in atTop, (H R : ℝ) ^ m ≤ (R : ℝ) ^ (1/3000 : ℝ) := by
  filter_upwards [H_power_le (m*3000)] with R h
  apply le_of_pow_le_pow_left₀ (n := 3000) (by decide) (by positivity)
  rw [← pow_mul, ← Real.rpow_mul_natCast (Nat.cast_nonneg R),
    show (1/3000 : ℝ) * ((3000 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  exact_mod_cast h

theorem eventually_ready {A : ℝ} (hW : WeightLaws Delta.weights A) :
    ∀ᶠ R : ℕ in atTop, ∃ B, Ready A R B := by
  obtain ⟨C,hrec⟩ := Recovery.recovery
  filter_upwards [eventually_regular,H_power_le C,eventually_pieces hW C,
    pow_tiny (C+1),pow_tiny (C+2),
    tendsto_height.eventually (eventually_ge_atTop (9 * denominatorCost A ^ 2))] with
      R h hr hp h₁ h₂ hc
  have hi : (J R : ℝ) ^ 2 ≤ H R := by exact_mod_cast H_lower R
  refine ⟨H R ^ C,h,hrec R (H R) h.H_ge hr,hp,?_,?_⟩
  · rw [Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans (by rwa [pow_succ] at h₁)
  · rw [Nat.cast_pow]
    have hb : (1 : ℝ) ≤ R := by exact_mod_cast h.pos
    calc
      _ = (H R : ℝ) ^ C * ((J R : ℝ) ^ 2 * (9 * denominatorCost A ^ 2)) := by ring
      _ ≤ (H R : ℝ) ^ C * (H R * (H R : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hi hc (by positivity) (by positivity)) (by positivity)
      _ = (H R : ℝ) ^ (C+2) := by rw [pow_add,sq]
      _ ≤ _ := h₂.trans (Real.rpow_le_rpow_of_exponent_le hb (by norm_num))


end Odd4.Assembly
