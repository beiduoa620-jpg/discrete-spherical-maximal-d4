module

public import Odd4.Sieve.Bonferroni
public import Odd4.Sieve.Parameters

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Sieve

/-!
# Size of the exceptional set of denominators

In the band R/j² < q ≤ 2R the reciprocal mass of integers lacking a
selected prime is O(l^10/j), where j = J R and l = J j.
-/

open Odd4.Low

variable {R : ℕ}

lemma J_ge (R : ℕ) : (1 : ℝ) ≤ J R := by exact_mod_cast J_pos R

lemma log_two_le : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma log_two_ge : 1 / 2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  rw [Real.log_inv] at h
  linarith

theorem mass_total {R : ℕ} (hr : 0 < R) :
    mass (Icc 1 (2 * R)) ≤ 3 * (J R : ℝ) := by
  rw [mass_Icc]
  refine (harmonic_le_one_add_log _).trans ?_
  have hr' : (↑(2*R : ℕ) : ℝ) ≤ 2 ^ (J R + 1) := by
    rw [pow_succ']
    exact_mod_cast Nat.mul_le_mul_left 2 (lt_pow_J R).le
  have h := Real.log_le_log (by positivity) hr'
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at h
  linarith [mul_le_mul_of_nonneg_left log_two_le
    (by positivity : (0 : ℝ) ≤ J R + 1), J_ge R]

lemma cut_le (R : ℕ) : smallCut R ≤ 2 * R :=
  (smallCut_le _).trans (by omega)

theorem Regular.mass_band (h : Regular R) : mass (band R) ≤ 5 * (J (J R) : ℝ) := by
  refine (mass_Ioc_bound h.cut_pos (cut_le R)).trans ?_
  have hj : (J R : ℝ) ≤ 2 ^ J (J R) := by exact_mod_cast (lt_pow_J (J R)).le
  have hx := h.cut_pos
  have hrat : (↑(2 * R : ℕ) : ℝ) / smallCut R ≤ 2 ^ (2 * J (J R) + 2) := by
    rw [div_le_iff₀ (by positivity), pow_add, Nat.mul_comm 2 (J (J R)), pow_mul]
    calc
      _ ≤ 2 * ((smallCut R : ℝ) * (2 * (J R : ℝ) ^ 2)) := by
        exact_mod_cast Nat.mul_le_mul_left 2 h.cut_lower
      _ = (J R : ℝ) ^ 2 * 2 ^ 2 * smallCut R := by ring
      _ ≤ _ := by gcongr
  have hr := h.pos
  have hl := Real.log_le_log (by positivity) hrat
  rw [Real.log_pow, Nat.cast_add, Nat.cast_mul (α := ℝ) 2 (J (J R)), Nat.cast_ofNat] at hl
  linarith [J_ge (J R), mul_le_mul_of_nonneg_left log_two_le
    (by positivity : (0 : ℝ) ≤ 2 * (J (J R) : ℝ) + 2)]

def densityCost : ℝ := Real.exp 10 * 128 ^ 8 * 512

lemma densityCost_pos : 0 < densityCost := by unfold densityCost; positivity

lemma Regular.pool_density (h : Regular R) :
    density (pool R) ≤ densityCost * (J (J R) : ℝ) ^ 9 / J R := by
  have hl := J_pos (J R)
  have hj := J_pos R
  have he : J R ^ 128 ≤ 2 ^ (128 * J (J R)) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (lt_pow_J _).le _
  have hd := density_medium (Z := upper R) (by change 0 < 128 * J (J R); positivity) he
  have hu : (z R : ℝ) * Real.log 2 ≤ (harmonic (upper R) : ℝ) := by
    have hr : (2 : ℝ) ^ z R ≤ ↑(upper R) + (1 : ℝ) := by
      unfold upper
      push_cast
      linarith
    have hx := Real.log_le_log (by positivity) hr
    rw [Real.log_pow] at hx
    exact hx.trans (by simpa using log_add_one_le_harmonic (upper R))
  have ha : (z R : ℝ) ≤ 2 * (harmonic (upper R) : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left log_two_ge (Nat.cast_nonneg (z R) : (0 : ℝ) ≤ z R)]
  have hb : (J R : ℝ) ≤ 256 * ↑(J (J R)) * (z R : ℝ) := by exact_mod_cast h.z_lower
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ density (pool R) * (256 * ↑(J (J R)) * (2 * (harmonic (upper R) : ℝ))) :=
      mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left ha (by positivity)))
        (density_nonneg _)
    _ = density (pool R) * (harmonic (upper R) : ℝ) * (512 * ↑(J (J R))) := by ring
    _ ≤ Real.exp 10 * (↑(128 * J (J R) : ℕ) : ℝ) ^ 8 * (512 * ↑(J (J R))) :=
      mul_le_mul_of_nonneg_right hd (by positivity)
    _ = _ := by unfold densityCost; push_cast; ring

lemma Regular.pool_tail (h : Regular R) :
    Real.exp (2 * mass (pool R)) / 2 ^ degree R ≤ Real.exp 10 / (J R : ℝ) := by
  have hj := J_pos R
  have he : pool R ⊆ R.primesLE := by
    intro p hp
    have hm := mem_medium.mp hp
    exact Nat.mem_primesLE.mpr ⟨hm.2.2.trans (upper_le h.pos), hm.1⟩
  have hd := primes_exp_le hj (lt_pow_J _).le he
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right hd (by positivity)).trans ?_
  rw [mul_assoc, ← pow_succ, degree, Nat.mul_comm, pow_mul]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact (pow_le_pow_right₀ (J_ge R) (by decide : 8 + 1 ≤ 32)).trans
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (lt_pow_J (J R)).le) _)


def rate (R : ℕ) : ℝ := (J (J R) : ℝ) ^ 10 / J R

theorem rate_ge (R : ℕ) : 1 / (J R : ℝ) ≤ rate R :=
  div_le_div_of_nonneg_right (one_le_pow₀ (J_ge _)) (by positivity)

theorem rate_pos (R : ℕ) : 0 < rate R := by
  have hj := J_pos R
  exact lt_of_lt_of_le (by positivity) (rate_ge _)

def missCost : ℝ := (densityCost + Real.exp 10) * 5 + 2

lemma missCost_pos : 0 < missCost := by
  have := densityCost_pos
  unfold missCost
  positivity

theorem Regular.miss_bound (h : Regular R) :
    mass ((band R).filter (avoids (pool R))) ≤ missCost * rate R := by
  have hk : Even (degree R) := by exact Even.mul_right (by decide : Even 32) _
  have hp : ∀ p ∈ pool R, p.Prime ∧ p ≤ upper R := fun p h =>
    ⟨(mem_medium.mp h).1,(mem_medium.mp h).2.2⟩
  refine (sieve_upper hk (upper_pos R) hp h.cut_pos (cut_le R)).trans ?_
  have hi : Real.exp (2 * mass (pool R)) / 2 ^ degree R ≤
      Real.exp 10 * (J (J R) : ℝ) ^ 9 / J R :=
    h.pool_tail.trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ (J_ge _))) (by positivity))
  have h1 := add_le_add h.pool_density hi
  have hc := densityCost_pos
  have h2 : 2 / (J R : ℝ) ≤ 2 * rate R := by
    rw [← mul_one_div (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (rate_ge R) (by norm_num)
  refine (add_le_add (mul_le_mul h1 h.mass_band (mass_nonneg _) (by positivity))
    (h.error.trans h2)).trans_eq ?_
  unfold missCost rate
  ring

lemma inv_square_tail {P Z : ℕ} (hP : 0 < P) (h : P ≤ Z) :
    ∑ n ∈ Ioc P Z, (1 : ℝ) / n ^ 2 ≤ 1 / P - 1 / Z := by
  induction Z, h using Nat.le_induction with
  | base => simp
  | succ Z h ih =>
    have hz := hP.trans_le h
    rw [sum_Ioc_succ_top h, Nat.cast_add, Nat.cast_one]
    have hi : (1 : ℝ) / (Z + 1 : ℝ)^2 ≤ 1 / Z - 1 / (Z + 1 : ℝ) := by
      field_simp
      linarith
    linarith


theorem pool_sq_bound (R : ℕ) :
    ∑ p ∈ pool R, 1 / (p : ℝ) ^ 2 ≤ 1 / (J R : ℝ) ^ 128 := by
  have hj := J_pos R
  let P := J R ^ 128
  let Z := max P (upper R)
  have hp : pool R ⊆ Ioc P Z := fun _ h => mem_Ioc.mpr
    ⟨(mem_medium.mp h).2.1, (mem_medium.mp h).2.2.trans (le_max_right _ _)⟩
  refine (sum_le_sum_of_subset_of_nonneg hp (fun _ _ _ => by positivity)).trans ?_
  refine (inv_square_tail (P := P) (by unfold P; positivity) (le_max_left _ _)).trans ?_
  rw [show (P : ℝ) = (J R : ℝ) ^ 128 by unfold P; push_cast; rfl]
  exact sub_le_self _ (by positivity)

def multiples (R d : ℕ) := (band R).filter (d ∣ ·)

lemma multiples_le {d : ℕ} (h : 0 < R) (hd : 0 < d) :
    mass (multiples R d) ≤ (1 / (d : ℝ)) * (3 * J R) := by
  refine le_trans (mass_mono (filter_subset_filter _ (band_subset R))) ?_
  exact (mass_multiples hd _).trans
    (mul_le_mul_of_nonneg_left (mass_total h) (by positivity))

def repeated (R : ℕ) := (pool R).biUnion (fun p => multiples R (p ^ 2))

theorem repeated_le (h : 0 < R) : mass (repeated R) ≤ 3 * rate R := by
  refine (mass_biUnion _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ pool R, 1 / (p : ℝ)^2 * (3 * J R) := by
      apply sum_le_sum
      intro p hp
      have hpos := (mem_medium.mp hp).1.pos
      simpa using multiples_le h (pow_pos hpos 2)
    _ ≤ 1 / (J R : ℝ)^128 * (3 * J R) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (pool_sq_bound R) (by positivity)
    _ ≤ 1 / (J R : ℝ)^2 * (3 * J R) := by
      have hj := J_pos R
      exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (J_ge R) (by decide))) (by positivity)
    _ = 3 * (1 / (J R : ℝ)) := by
      have hj := J_pos R
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (rate_ge R) (by norm_num)

def excluded (R : ℕ) := (band R).filter (avoids (pool R)) ∪ repeated R

theorem Regular.excluded_le (h : Regular R) :
    mass (excluded R) ≤ (missCost + 3) * rate R := by
  rw [add_mul]
  exact (mass_union _ _).trans (add_le_add h.miss_bound (repeated_le h.pos))

structure Split (R q p L : ℕ) : Prop where
  mem : q ∈ band R
  prime : Nat.Prime p
  large : J R ^ 128 < p
  small : p ≤ upper R
  eq : q = p * L
  pos : 0 < L
  cop : p.Coprime L

theorem exists_split {q : ℕ} (hq : q ∈ band R ∧ q ∉ excluded R) : ∃ p L : ℕ, Split R q p L := by
  rw [excluded, mem_union, not_or] at hq
  have h := hq.1
  have hn := hq.2.1
  have hn' := hq.2.2
  have ha : ¬avoids (pool R) q := fun he => hn (mem_filter.mpr ⟨h,he⟩)
  unfold avoids at ha
  push Not at ha
  let p := ha.choose
  have hp : p.Prime ∧ J R ^ 128 < p ∧ p ≤ upper R := mem_medium.mp ha.choose_spec.1
  have hpr := hp.1
  have hbig := hp.2.1
  have hsmall := hp.2.2
  let L := q / p
  have he : q = p * L := (Nat.mul_div_cancel' ha.choose_spec.2).symm
  have hq0 : 0 < q := (Nat.zero_le _).trans_lt (mem_band.mp h).1
  have hl : 0 < L := by
    rw [he] at hq0
    exact Nat.pos_of_mul_pos_left hq0
  refine ⟨p,L,h,hpr,hbig,hsmall,he,hl,hpr.coprime_iff_not_dvd.mpr ?_⟩
  intro hd
  have hd2 : p ^ 2 ∣ q := by rw [sq, he]; exact Nat.mul_dvd_mul_left p hd
  rw [repeated, mem_biUnion] at hn'
  apply hn'
  refine ⟨p,ha.choose_spec.1,?_⟩
  rw [multiples,mem_filter]
  exact ⟨h,hd2⟩

theorem Split.scale {q p L : ℕ} (hs : Split R q p L) : R < H R * L := by
  have h := mul_gt_of_mem_band hs.mem
  rw [hs.eq] at h
  rw [H, mul_assoc, mul_comm (J R ^ 2)]
  exact h.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right L hs.small))

theorem Split.odd {q p L : ℕ} (hs : Split R q p L) (h : Regular R) : 2 < p := by
  have hl := h.logs
  have hj := J_pos (J R)
  exact lt_of_le_of_lt ((show 2 ≤ J R by omega).trans (Nat.le_self_pow
    (by decide : 128 ≠ 0) _)) hs.large


end Odd4.Sieve
