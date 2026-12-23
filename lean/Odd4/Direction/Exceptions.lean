module

public import Odd4.Direction.Normal
public import Odd4.Sieve.Estimate

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Direction

/-!
# Exceptional denominators at one centre

A prime can destroy the nondegeneracy of the normal only if it
divides Q(w). A second obstruction is a step L in a direction not
orthogonal to w. We discard all the corresponding multiples pL with
p in the sieving interval. This permits the prime factor to be chosen
independently of the centre.
-/

open Odd4.Recovery Odd4.Sieve Odd4.Low

variable {R q p L : ℕ} {E : Finset Point} {n : Point → ℕ} {x w : Point}

def factors (R : ℕ) (w : Point) : Finset ℕ :=
  (Q w).natAbs.primeFactors.filter (fun p => (J R)^128 < p)

def isotropic (R : ℕ) (w : Point) := (factors R w).biUnion (multiples R)

lemma card_primeFactors {m : ℕ} (hm : 0 < m) (hr : m ≤ R) :
    m.primeFactors.card ≤ J R := by
  have h : 2 ^ m.primeFactors.card ≤ m := by
    rw [← prod_const]
    refine le_trans ?_ (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m))
    exact prod_le_prod fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le
  by_contra! he
  exact (lt_pow_J R).not_ge ((Nat.pow_le_pow_right (by decide) he.le).trans (h.trans hr))

lemma Normal.Q_le (hw : Normal R (H R) E n x w) (h : Regular R) :
    (Q w).natAbs ≤ R := by
  have he : ((Q w).natAbs : ℤ) = Q w := by rw [Int.natCast_natAbs, abs_of_pos hw.pos]
  have hl : ((Q w).natAbs : ℤ) ≤ (H R : ℤ)^20 := by rw [he]; exact hw.short
  exact le_trans (by exact_mod_cast hl) h.height

lemma Normal.factors_card (hw : Normal R (H R) E n x w) (h : Regular R) :
    (factors R w).card ≤ J R :=
  (card_filter_le _ _).trans
    (card_primeFactors (Int.natAbs_pos.mpr hw.pos.ne') (hw.Q_le h))

theorem Normal.isotropic_mass (hw : Normal R (H R) E n x w) (h : Regular R) :
    mass (isotropic R w) ≤ 3 / (J R : ℝ)^12 := by
  have hj := J_pos R
  refine (mass_biUnion _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ factors R w, 1 / (J R : ℝ)^14 * (3 * J R) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp',hbig⟩ := mem_filter.mp hp
      refine (multiples_le h.pos (Nat.mem_primeFactors.mp hp').1.pos).trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (Nat.pow_le_pow_right hj (by decide : 14 ≤ 128)).trans hbig.le
    _ ≤ (J R : ℝ) * (1 / (J R : ℝ)^14 * (3 * J R)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw.factors_card h) (by positivity)
    _ = _ := by field_simp

theorem Normal.good_prime (hw : Normal R (H R) E n x w)
    (hs : Split R q p L) (hnot : q ∉ isotropic R w) : ¬p ∣ (Q w).natAbs := by
  intro hd
  have hp : p ∈ factors R w :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hs.prime,hd,Int.natAbs_ne_zero.mpr hw.pos.ne'⟩,hs.large⟩
  exact hnot (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hs.mem,L,hs.eq⟩⟩)

def transverse (B : ℕ) (w : Point) : Finset Point :=
  (cube B).filter (fun u => dotProduct w u ≠ 0)

def crossed (R : ℕ) (E : Finset Point) (n : Point → ℕ) (x w : Point) :=
  (transverse (H R) w).biUnion fun u =>
    ((Icc 1 (upper R) ×ˢ steps R (H R) E n x u).image (fun a => a.1 * a.2))

theorem transverse_card {B : ℕ} (hb : 0 < B) (w : Point) :
    (transverse B w).card ≤ 81 * B ^ 4 := by
  refine (card_filter_le _ _).trans ?_
  rw [card_cube, show 81 * B ^ 4 = (3 * B) ^ 4 by ring]
  exact Nat.pow_le_pow_left (by omega) _

theorem Normal.steps_card (hw : Normal R (H R) E n x w)
    {u : Point} (hu : u ∈ transverse (H R) w) :
    H R ^ 12 * (steps R (H R) E n x u).card < R := by
  obtain ⟨hc,hn⟩ := mem_filter.mp hu
  have hne : u ≠ 0 := by intro he; rw [he,dotProduct_zero] at hn; contradiction
  exact lt_of_not_ge (fun h => hn (hw.perp u ⟨hne,hc,h⟩))


theorem Normal.crossed_card (hw : Normal R (H R) E n x w) (h : Regular R) :
    H R ^ 7 * (crossed R E n x w).card ≤ 81 * R := by
  have hb : 0 < H R := lt_of_lt_of_le (by decide) h.H_ge
  have hu : upper R ≤ H R := Nat.le_mul_of_pos_left _ (pow_pos (J_pos R) _)
  apply (Nat.mul_le_mul_left_iff (by positivity : 0 < H R ^ 5)).mp
  rw [← mul_assoc, ← pow_add, show 5 + 7 = 12 by rfl]
  refine le_trans (Nat.mul_le_mul_left _ (card_biUnion_le (s := transverse (H R) w))) ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ _u ∈ transverse (H R) w, H R * R := by
      apply sum_le_sum
      intro u hu'
      refine le_trans (Nat.mul_le_mul_left _ card_image_le) ?_
      rw [card_product, Nat.card_Icc]
      have hcard : upper R + 1 - 1 ≤ H R := by omega
      rw [mul_left_comm]
      exact Nat.mul_le_mul hcard (hw.steps_card hu').le
    _ = (transverse (H R) w).card * (H R * R) := by simp
    _ ≤ 81 * H R ^ 4 * (H R * R) := Nat.mul_le_mul_right _ (transverse_card hb _)
    _ = _ := by ring

lemma band_inter_mass {S : Finset ℕ} (hr : 0 < R) :
    mass (band R ∩ S) ≤ (S.card : ℝ) * ((J R : ℝ) ^ 2 / R) := by
  calc
    _ ≤ ∑ _q ∈ band R ∩ S, (J R : ℝ) ^ 2 / R := by
      apply sum_le_sum
      intro q hq
      have h := (mem_inter.mp hq).1
      have hq' : 0 < q := (Nat.zero_le _).trans_lt (mem_band.mp h).1
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
      exact_mod_cast (mul_gt_of_mem_band h).le
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_le_card (inter_subset_right (s₁ := band R) (s₂ := S))) (by positivity)

theorem Normal.crossed_mass (hw : Normal R (H R) E n x w) (h : Regular R) :
    mass (band R ∩ crossed R E n x w) ≤ 81 / (J R : ℝ)^12 := by
  refine (band_inter_mass h.pos).trans ?_
  have hj := J_pos R
  have hr := h.pos
  have h1 : J R ^ 14 ≤ H R ^ 7 := by
    simpa only [← pow_mul] using Nat.pow_le_pow_left (H_lower R) 7
  have he := (Nat.mul_le_mul_right _ h1).trans (hw.crossed_card h)
  have he' : (J R : ℝ)^14 * (crossed R E n x w).card ≤ 81 * (R : ℝ) := by exact_mod_cast he
  field_simp
  linarith only [he']

def exceptional (R : ℕ) (E : Finset Point) (n : Point → ℕ) (x w : Point) :=
  isotropic R w ∪ (band R ∩ crossed R E n x w)

theorem Normal.exceptional_mass (hw : Normal R (H R) E n x w) (h : Regular R) :
    mass (exceptional R E n x w) ≤ 84 / (J R : ℝ)^12 := by
  refine ((mass_union _ _).trans
    (add_le_add (hw.isotropic_mass h) (hw.crossed_mass h))).trans_eq ?_
  ring

theorem exceptional_step {u : Point} (hs : Split R q p L)
    (hnot : q ∉ exceptional R E n x w)
    (hu : u ∈ cube (H R)) (hl : L ∈ steps R (H R) E n x u) :
    dotProduct w u = 0 := by
  by_contra he
  apply hnot
  refine mem_union_right _ (mem_inter.mpr ⟨hs.mem,?_⟩)
  refine mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨hu,he⟩,?_⟩
  exact mem_image.mpr ⟨(p,L), mem_product.mpr
    ⟨mem_Icc.mpr ⟨hs.prime.pos,hs.small⟩,hl⟩,hs.eq.symm⟩


end Odd4.Direction
