module

public import Odd4.Weighted.Theorem

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Weighted

/-!
# Selecting any finite set of valuations

The cost on squared weak norms is comparable to the number of allowed
valuations, with no dependence on their locations. If all valuations are
allowed the output for the point mass already has an infinite level set.
-/

open scoped ENNReal

def classes (I : Finset ℕ) (m : ℕ) := 0 < m ∧ m.factorization 2 ∈ I

def classWeight (I : Finset ℕ) (j : ℕ) : ℝ := if j ∈ I then 1 else 0

variable {I : Finset ℕ} {C : ℝ}

theorem classWeight_nonneg (I : Finset ℕ) (j : ℕ) : 0 ≤ classWeight I j := by
  unfold classWeight
  split <;> norm_num

theorem class_nonempty (hi : I.Nonempty) : ∃ m, classes I m := by
  obtain ⟨j,hj⟩ := hi
  exact ⟨2^j*1,by positivity,by rw [factorization_two odd_one]; exact hj⟩

theorem class_set (hi : I.Nonempty) {f : Point → ℂ} (hf : Summable (fun y => ‖f y‖ ^ 2))
    {t : ℝ} (ht : 0 < t) :
    {x | ENNReal.ofReal t < maximal false (classWeight I) f x} =
      {x | t < Odd4.maximal (classes I) f x} := by
  ext x
  simp only [Set.mem_ofPred,lt_maximal_iff _ _ _ _ ht.le,
    Odd4.lt_maximal_iff (class_nonempty hi) hf,value_false]
  constructor
  · rintro ⟨j,a,ha,he⟩
    have hj : j ∈ I := by
      by_contra hn
      rw [classWeight,ite_eq_right hn,zero_mul] at he
      exact ht.not_gt he
    refine ⟨2^j*a,⟨mul_pos (by positivity) ha.pos,by rw [factorization_two ha];exact hj⟩,?_⟩
    rwa [classWeight,ite_eq_left hj,one_mul] at he
  · rintro ⟨n,⟨hn,hj⟩,he⟩
    obtain ⟨j,a,ha,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
    rw [factorization_two ha] at hj
    exact ⟨j,a,ha,by rwa [classWeight,ite_eq_left hj,one_mul]⟩

theorem class_bound (hi : I.Nonempty) :
    WeakBound (classWeight I) 2 C ↔ Weak22 (classes I) C := by
  rw [← weakActual_iff_finite]
  unfold WeakActual Weak22
  simp only [Real.rpow_two]
  have he {z t d : ℝ} (ht : 0 < t) :
      t^2 * z ≤ C * d ↔ z ≤ C * (t^2)⁻¹ * d := by
    rw [← div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
  constructor
  · intro h f hf t ht
    have hx := h f hf t ht
    rwa [class_set hi hf ht,he ht] at hx
  · intro h f hf t ht
    rw [class_set hi hf ht,he ht]
    exact h f hf t ht

theorem class_sum (I : Finset ℕ) :
    SeqStrong (classWeight I) 2 C ↔ (I.card : ℝ) ≤ C := by
  have h (S : Finset ℕ) :
      (∑ j ∈ S, classWeight I j ^ (2 : ℝ)) = ((S ∩ I).card : ℝ) := by
    have he : (∑ j ∈ S, classWeight I j ^ (2 : ℝ)) =
        ∑ j ∈ S, if j ∈ I then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro j _
      rw [Real.rpow_two,classWeight]
      split <;> norm_num
    rw [he,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    congr 2
  constructor
  · intro hb
    simpa only [h,inter_self] using hb I
  · intro hb S
    rw [h]
    exact le_trans (by exact_mod_cast card_le_card (inter_subset_right (s₁ := S) (s₂ := I))) hb

theorem classes_sharp :
    ∃ K : ℝ, 0 < K ∧ ∀ I : Finset ℕ, I.Nonempty →
      Weak22 (classes I) (K * I.card) ∧
      ∀ C : ℝ, 0 ≤ C → Weak22 (classes I) C → (I.card : ℝ) ≤ K * C := by
  obtain ⟨⟨K,hK,h⟩,_⟩ := Odd4.valuation_weights
  refine ⟨K,hK,?_⟩
  intro I hi
  have ht := h (classWeight I) (classWeight_nonneg I)
  refine ⟨(class_bound hi).mp
    ((ht I.card (Nat.cast_nonneg _)).1 ((class_sum I).mpr le_rfl)),?_⟩
  intro C hC hweak
  exact (class_sum I).mp ((ht C hC).2 ((class_bound hi).mpr hweak))

theorem unrestricted_delta :
    {x | 1/48 < Odd4.maximal (fun m => 0 < m) delta x}.Infinite := by
  choose v hv using fun j : ℕ => sphere_nonempty (2^j)
  have hinj : Function.Injective v := by
    intro j k h
    have he := Below.sphere_unique (hv j) (show v j ∈ sphere (2^k) by rw [h];exact hv k)
    exact (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective he
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨j,rfl⟩
  apply (Odd4.lt_maximal_iff ⟨1,by decide⟩ delta_summable_sq _ _).mpr
  refine ⟨2^j,by positivity,?_⟩
  rw [norm_avg_delta (hv j)]
  apply lt_of_lt_of_le (by norm_num : (1:ℝ)/48 < 1/24)
  exact one_div_le_one_div_of_le (card_sphere_pos _) (by exact_mod_cast Below.sphere_card_pow_le j)


end Odd4.Weighted
