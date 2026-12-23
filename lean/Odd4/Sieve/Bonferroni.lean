module

public import Odd4.Sieve.Product
public import Mathlib.Data.Nat.Squarefree

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Sieve

/-!
# A finite upper-bound sieve

Pairing subsets which differ by one element proves the upper bound at
an even truncation. Giving each selected prime an extra factor of two
controls the tail of the main product.
-/

def divisor (T : Finset ℕ) := ∏ p ∈ T, p

def subsets (A : Finset ℕ) (K : ℕ) : Finset (Finset ℕ) :=
  A.powerset.filter (fun T => T.card ≤ K)

lemma mem_subsets {A T : Finset ℕ} {K : ℕ} :
    T ∈ subsets A K ↔ T ⊆ A ∧ T.card ≤ K := by simp [subsets]

lemma divisor_pos {T : Finset ℕ} (hT : ∀ p ∈ T, Nat.Prime p) :
    0 < divisor T := prod_pos fun _ hp => (hT _ hp).pos

lemma divisor_dvd {T : Finset ℕ} (hT : ∀ p ∈ T, Nat.Prime p) {q : ℕ} (hq : q ≠ 0) :
    divisor T ∣ q ↔ ∀ p ∈ T, p ∣ q := by
  constructor
  · exact fun h _ hp => dvd_trans (dvd_prod_of_mem (fun p : ℕ => p) hp) h
  · intro h
    exact dvd_trans (prod_dvd_prod_of_subset _ _ (fun p => p)
      (show T ⊆ q.primeFactors from fun p hp => Nat.mem_primeFactors.mpr
        ⟨hT p hp,h p hp,hq⟩)) (Nat.prod_primeFactors_dvd q)

lemma subsets_card {A : Finset ℕ} {K Z : ℕ} (hZ : 0 < Z)
    (hA : ∀ p ∈ A, Nat.Prime p ∧ p ≤ Z) :
    (subsets A K).card ≤ Z ^ K := by
  have hp {T : Finset ℕ} (h : T ∈ subsets A K) : ∀ p ∈ T, Nat.Prime p :=
    fun p ht => (hA _ ((mem_subsets.mp h).1 ht)).1
  have hi : Set.InjOn divisor ↑(subsets A K) := by
    intro T hT U hU he
    have h := congrArg Nat.primeFactors he
    unfold divisor at h
    rwa [Nat.primeFactors_prod (hp hT), Nat.primeFactors_prod (hp hU)] at h
  have hs : (subsets A K).image divisor ⊆ Icc 1 (Z ^ K) := by
    intro n hn
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hn
    refine mem_Icc.mpr ⟨divisor_pos (hp hT),?_⟩
    have h := mem_subsets.mp hT
    calc
      _ ≤ ∏ _p ∈ T, Z := prod_le_prod fun p h' => (hA p (h.1 h')).2
      _ = Z ^ T.card := prod_const _
      _ ≤ _ := Nat.pow_le_pow_right hZ h.2
  simpa [card_image_of_injOn hi] using card_le_card hs

lemma alternating_nonneg {K : ℕ} (hk : Even K) {B : Finset ℕ} (hB : B.Nonempty) :
    0 ≤ ∑ T ∈ subsets B K, (-1 : ℝ) ^ T.card := by
  obtain ⟨p,hp⟩ := hB
  let A := B.erase p
  have hp' : p ∉ A := notMem_erase _ _
  have hBA : B = insert p A := (insert_erase hp).symm
  rw [hBA, subsets, sum_filter, sum_powerset_insert hp', ← sum_add_distrib]
  apply sum_nonneg
  intro T ht
  rw [card_insert_of_notMem (fun h => hp' (mem_powerset.mp ht h))]
  rcases lt_trichotomy T.card K with h|h|h
  · rw [ite_eq_left h.le, ite_eq_left (show T.card + 1 ≤ K from h), pow_succ]
    linarith
  · rw [h, ite_eq_left le_rfl, ite_eq_right (by omega), hk.neg_one_pow]
    norm_num
  · rw [ite_eq_right (not_le.mpr h), ite_eq_right (by omega)]
    simp

lemma indicator_upper {A : Finset ℕ} {K q : ℕ} (hk : Even K)
    (hA : ∀ p ∈ A, Nat.Prime p) (hq : q ≠ 0) :
    (if avoids A q then (1 : ℝ) else 0) ≤
      ∑ T ∈ subsets A K, if divisor T ∣ q then (-1 : ℝ) ^ T.card else 0 := by
  let B := A.filter (· ∣ q)
  have he : (subsets A K).filter (fun T => divisor T ∣ q) = subsets B K := by
    ext T
    simp only [mem_filter, mem_subsets]
    constructor
    · rintro ⟨⟨ht,hc⟩,hd⟩
      exact ⟨fun p h => mem_filter.mpr ⟨ht h,
        (divisor_dvd (fun p hp => hA p (ht hp)) hq).mp hd p h⟩,hc⟩
    · rintro ⟨ht,hc⟩
      have hs : T ⊆ A := fun _ h => (mem_filter.mp (ht h)).1
      exact ⟨⟨hs,hc⟩,(divisor_dvd (fun p h => hA p (hs h)) hq).mpr
        (fun _ h => (mem_filter.mp (ht h)).2)⟩
  rw [← sum_filter, he]
  by_cases h : avoids A q
  · have hempty : B = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp =>
      h p (mem_filter.mp hp).1 (mem_filter.mp hp).2
    simp [h, hempty, subsets, sum_filter]
  · rw [ite_eq_right h]
    apply alternating_nonneg hk
    unfold avoids at h
    push Not at h
    obtain ⟨p,hp,hd⟩ := h
    exact ⟨p,mem_filter.mpr ⟨hp,hd⟩⟩


lemma divisor_product (A : Finset ℕ) (b : ℝ) :
    ∑ T ∈ A.powerset, b ^ T.card / (divisor T : ℝ) = ∏ p ∈ A, (1 + b / p) := by
  rw [prod_one_add]
  apply sum_congr rfl
  intro T _
  rw [prod_div_distrib, prod_const, divisor, Nat.cast_prod]

lemma product_plus_exp (A : Finset ℕ) :
    ∏ p ∈ A, (1 + 2 / (p : ℝ)) ≤ Real.exp (2 * mass A) := by
  unfold mass
  rw [mul_sum, Real.exp_sum]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro p _
  rw [mul_one_div, add_comm]
  exact Real.add_one_le_exp _

lemma truncated_product (A : Finset ℕ) (K : ℕ) :
    ∑ T ∈ subsets A K, (-1 : ℝ) ^ T.card / (divisor T : ℝ) ≤
      density A + Real.exp (2 * mass A) / 2 ^ K := by
  have he : density A = ∑ T ∈ A.powerset, (-1 : ℝ) ^ T.card / (divisor T : ℝ) := by
    rw [divisor_product, density]
    simp_rw [neg_div, sub_eq_add_neg]
  refine le_trans ?_ (add_le_add_right
    (div_le_div_of_nonneg_right (product_plus_exp A) (by positivity : (0 : ℝ) ≤ 2 ^ K)) _)
  rw [he, ← divisor_product, sum_div, ← sum_add_distrib, subsets, sum_filter]
  apply sum_le_sum
  intro T _
  split
  · exact le_add_of_nonneg_right (by positivity)
  · rename_i h
    have hi : (1 : ℝ) ≤ 2 ^ T.card / 2 ^ K :=
      (one_le_div (by positivity)).mpr
        (pow_le_pow_right₀ (by norm_num) (lt_of_not_ge h).le)
    have h1 : -1 ≤ (-1 : ℝ) ^ T.card := by
      simpa using neg_abs_le ((-1 : ℝ) ^ T.card)
    rw [div_right_comm ((2 : ℝ) ^ T.card), ← add_div]
    exact div_nonneg (by linarith) (by positivity)


lemma discrepancy_multiple {T : Finset ℕ} {X Y : ℕ} (hT : ∀ p ∈ T, Nat.Prime p)
    (hx : 0 < X) (hxy : X ≤ Y) :
    (-1 : ℝ) ^ T.card * mass ((Ioc X Y).filter (divisor T ∣ ·)) ≤
      (-1 : ℝ) ^ T.card / (divisor T : ℝ) * mass (Ioc X Y) + 1 / X := by
  have he : (-1 : ℝ) ^ T.card * discrepancy (divisor T) X Y ≤ 1 / X := by
    apply le_trans (le_abs_self _)
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact discrepancy_bound (divisor_pos hT) hx hxy
  unfold discrepancy at he
  rw [mul_sub, ← mul_div_assoc, mul_comm _ (mass (Ioc X Y)), mul_div_assoc, mul_comm] at he
  linarith

lemma sum_sieve {A : Finset ℕ} {K X Y : ℕ} (hk : Even K)
    (hA : ∀ p ∈ A, Nat.Prime p) :
    mass ((Ioc X Y).filter (avoids A)) ≤
      ∑ T ∈ subsets A K, (-1 : ℝ) ^ T.card * mass ((Ioc X Y).filter (divisor T ∣ ·)) := by
  simp only [mass, sum_filter, mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro q hq
  have h := mul_le_mul_of_nonneg_right (indicator_upper hk hA
    (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le X) (mem_Ioc.mp hq).1)))
    (by positivity : (0 : ℝ) ≤ 1 / q)
  simpa only [sum_mul, ite_mul, mul_ite, zero_mul, mul_zero, one_mul] using h

theorem sieve_upper {A : Finset ℕ} {K Z X Y : ℕ} (hk : Even K) (hz : 0 < Z)
    (hA : ∀ p ∈ A, Nat.Prime p ∧ p ≤ Z) (hx : 0 < X) (hxy : X ≤ Y) :
    mass ((Ioc X Y).filter (avoids A)) ≤
      (density A + Real.exp (2 * mass A) / 2 ^ K) * mass (Ioc X Y) +
        (Z : ℝ) ^ K / X := by
  refine (sum_sieve hk (fun p h => (hA p h).1)).trans ?_
  refine le_trans (sum_le_sum (s := subsets A K)
    (fun T ht => discrepancy_multiple
      (T := T) (fun p h => (hA p ((mem_subsets.mp ht).1 h)).1) hx hxy)) ?_
  rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul, mul_one_div]
  apply add_le_add (mul_le_mul_of_nonneg_right (truncated_product A K) (mass_nonneg _))
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast subsets_card hz hA


end Odd4.Sieve
