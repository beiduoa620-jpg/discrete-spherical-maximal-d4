module

public import Odd4.Low.Heat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Frequency masks independent of scale

The radius of the neighbourhood of a frequency of order `s` is
`1 / (100*s²)`. On a dyadic interval of orders at most one primitive
frequency is selected at any point. This follows from the explicit
constant in the small-cube count.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset Odd4.Finite

def maskRadius (s : ℕ) : ℝ := 1 / (100 * (s : ℝ) ^ 2)

theorem maskRadius_pos {s : ℕ} (hs : 0 < s) : 0 < maskRadius s := by
  unfold maskRadius
  positivity

theorem maskRadius_mono {s S : ℕ} (hS : 0 < S) (hs : S ≤ s) :
    maskRadius s ≤ maskRadius S := by
  unfold maskRadius
  gcongr

theorem maskRadius_small {s : ℕ} (hs : 0 < s) :
    32 * s * maskRadius s ≤ 1 := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  unfold maskRadius
  field_simp
  linarith

variable {s N S : ℕ} [NeZero s] [NeZero N]

theorem grid_near_unique (ξ : RealVec) (b c : Vec s)
    (hb : maxDist (frequency b - ξ) ≤ maskRadius s)
    (hc : maxDist (frequency c - ξ) ≤ maskRadius s) : b = c := by
  let P := ({centered ξ b, centered ξ c} : Finset GridPoint)
  have hs := Nat.pos_of_ne_zero (NeZero.ne s)
  have hp (p : GridPoint) (h : p ∈ P) :
      s ≤ p.1 ∧ p.1 < 2 * s ∧ Near ξ (maskRadius s) p := by
    rcases mem_insert.mp h with he | he
    · rw [he]
      exact ⟨le_rfl, show s < 2 * s by omega, (centered_near _ _).mono hb⟩
    · rw [mem_singleton.mp he]
      exact ⟨le_rfl, show s < 2 * s by omega, (centered_near _ _).mono hc⟩
  apply centered_inj ξ
  exact denom_injective_small le_rfl (maskRadius_small hs) (maskRadius_pos hs) hp
    (show centered ξ b ∈ P by simp [P]) (show centered ξ c ∈ P by simp [P]) rfl

def mask (s : ℕ) [NeZero s] (N : ℕ) [NeZero N] (γ : Exact s) (ξ : Vec N) : ℂ :=
  if maxDist (frequency γ.val - frequency ξ) ≤ maskRadius s then 1 else 0

def maskMass (s : ℕ) (f : Vec N → ℂ) : ℝ :=
  if hs : s = 0 then 0 else
    have : NeZero s := ⟨hs⟩
    mass (mask s N) f

theorem maskMass_eq (s : ℕ) [NeZero s] (f : Vec N → ℂ) :
    maskMass s f = mass (mask s N) f := by rw [maskMass, dite_eq_right (NeZero.ne s)]

theorem maskMass_nonneg (s : ℕ) (f : Vec N → ℂ) : 0 ≤ maskMass s f := by
  by_cases hs : s = 0
  · rw [maskMass, dite_eq_left hs]
  have : NeZero s := ⟨hs⟩
  rw [maskMass_eq]
  exact mass_nonneg _ _

theorem sum_mask_band (I : Finset ℕ) [∀ s : I, NeZero s.val]
    (hI : ∀ s ∈ I, S ≤ s ∧ s < 2 * S) (hS : 0 < S) (ξ : Vec N) :
    ∑ p : BandIndex I, ‖mask p.1.val N p.2 ξ‖ ≤ 1 := by
  let near (p : BandIndex I) :=
    maxDist (frequency p.2.val - frequency ξ) ≤ maskRadius p.1.val
  let F := univ.filter near
  let point (p : BandIndex I) := centered (frequency ξ) p.2.val
  have hinj : Function.Injective point := band_centered_inj I (frequency ξ)
  have hp (z : GridPoint) (hz : z ∈ F.image point) :
      S ≤ z.1 ∧ z.1 < 2 * S ∧ Near (frequency ξ) (maskRadius S) z := by
    obtain ⟨p, h, rfl⟩ := mem_image.mp hz
    obtain ⟨hs₁, hs₂⟩ := hI p.1.val p.1.property
    have hnear : maxDist (frequency p.2.val - frequency ξ) ≤ maskRadius p.1.val :=
      (mem_filter.mp h).2
    exact ⟨hs₁, hs₂, (centered_near _ _).mono (hnear.trans (maskRadius_mono hS hs₁))⟩
  have hprim (z : GridPoint) (hz : z ∈ F.image point) : Primitive z := by
    obtain ⟨p, _, rfl⟩ := mem_image.mp hz
    exact exact_primitive _ _
  have hc := count_small hS (maskRadius_pos hS) (maskRadius_small hS) hp hprim
  rw [card_image_of_injOn hinj.injOn] at hc
  have hlt : (F.card : ℝ) < 2 := by
    refine hc.trans_lt ?_
    rw [maskRadius]
    field_simp
    norm_num
  have hcard : F.card ≤ 1 := Nat.le_of_lt_succ (by exact_mod_cast hlt)
  have he (p : BandIndex I) : ‖mask p.1.val N p.2 ξ‖ = if near p then 1 else 0 := by
    dsimp only [mask, near]
    split <;> simp
  simp only [he, sum_boole]
  exact_mod_cast hcard

theorem maskMass_band {I : Finset ℕ} (hI : ∀ s ∈ I, S ≤ s ∧ s < 2 * S)
    (hS : 0 < S) (f : Vec N → ℂ) :
    ∑ s ∈ I, maskMass s f ≤ ∑ x, ‖f x‖ ^ 2 := by
  have : ∀ s : I, NeZero s.val := fun s => ⟨(hS.trans_le (hI _ s.property).1).ne'⟩
  have he : (∑ s ∈ I, maskMass s f) = ∑ s : I, mass (mask s.val N) f := by
    rw [← sum_attach]
    exact sum_congr rfl fun s _ => maskMass_eq s.val f
  rw [he]
  simpa only [one_mul] using
    sum_mass_family I (fun s => mask s.val N) f (sum_mask_band I hI hS)

theorem sum_mask_single_order (s : ℕ) [NeZero s] (ξ : Vec N) :
    ∑ γ : Exact s, ‖mask s N γ ξ‖ ≤ 1 := by
  let P (γ : Exact s) := maxDist (frequency γ.val - frequency ξ) ≤ maskRadius s
  have hc : (univ.filter P).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    exact Subtype.ext (grid_near_unique _ _ _ (mem_filter.mp ha).2 (mem_filter.mp hb).2)
  have he (γ : Exact s) : ‖mask s N γ ξ‖ = if P γ then 1 else 0 := by
    dsimp only [mask, P]
    split <;> simp
  simp only [he, sum_boole]
  exact_mod_cast hc

end Odd4.Low
