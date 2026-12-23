module

public import Odd4.Sieve.Primes

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Sieve

/-!
# The main product in the sieve

We compare the product over small primes with the harmonic sum left
after sieving. The comparison is in the useful direction because dividing
by a prime preserves all the previous exclusions.
-/

def avoids (A : Finset ℕ) (n : ℕ) : Prop := ∀ p ∈ A, ¬ p ∣ n

instance (A : Finset ℕ) (n : ℕ) : Decidable (avoids A n) := by
  unfold avoids
  infer_instance

def density (A : Finset ℕ) : ℝ := ∏ p ∈ A, (1 - 1 / (p : ℝ))

theorem density_nonneg (A : Finset ℕ) : 0 ≤ density A := by
  apply prod_nonneg
  intro p _
  by_cases hp : p = 0
  · simp [hp]
  exact sub_nonneg.mpr (div_le_self zero_le_one (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp))

theorem scale_mass {p : ℕ} (hp : 0 < p) (S : Finset ℕ) :
    mass (S.image (fun n => p * n)) = (1 / p : ℝ) * mass S := by
  rw [mass, sum_image (show Set.InjOn (fun n => p * n) ↑S from
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h), mass, mul_sum]
  apply sum_congr rfl
  intro n _
  rw [Nat.cast_mul, div_mul_div_comm, one_mul]

theorem mass_multiples {p : ℕ} (hp : 0 < p) (Y : ℕ) :
    mass ((Icc 1 Y).filter (p ∣ ·)) ≤ (1 / p : ℝ) * mass (Icc 1 Y) := by
  rw [← scale_mass hp]
  apply mass_mono
  intro n hn
  obtain ⟨hn', hd⟩ := mem_filter.mp hn
  obtain ⟨hn0, hnY⟩ := mem_Icc.mp hn'
  exact mem_image.mpr ⟨n / p, mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn0 hd) hp,
    (Nat.div_le_self _ _).trans hnY⟩, Nat.mul_div_cancel' hd⟩

theorem sift_mass_lower (A : Finset ℕ) (Y : ℕ) (hA : ∀ p ∈ A, 0 < p) :
    density A * mass (Icc 1 Y) ≤ mass ((Icc 1 Y).filter (avoids A)) := by
  induction A using Finset.induction_on with
  | empty =>
    have hz : (Icc 1 Y).filter (avoids ∅) = Icc 1 Y := by ext; simp [avoids]
    simp [density, hz]
  | @insert p A hp ih =>
    let S := (Icc 1 Y).filter (avoids A)
    have hp' := hA p (mem_insert_self _ _)
    have hm : (S.filter (p ∣ ·)) ⊆ S.image (fun m => p * m) := by
      intro n hn
      obtain ⟨hns, hpn⟩ := mem_filter.mp hn
      obtain ⟨hn0, hav⟩ := mem_filter.mp hns
      obtain ⟨h1, h2⟩ := mem_Icc.mp hn0
      refine mem_image.mpr ⟨n / p, mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd h1 hpn) hp', (Nat.div_le_self _ _).trans h2⟩, ?_⟩,
          Nat.mul_div_cancel' hpn⟩
      exact fun q hq hqd => hav q hq (hqd.trans (Nat.div_dvd_of_dvd hpn))
    have hsplit : mass ((Icc 1 Y).filter (avoids (insert p A))) + mass (S.filter (p ∣ ·)) =
        mass S := by
      have hkeep : (Icc 1 Y).filter (avoids (insert p A)) =
          S.filter (fun n => ¬ p ∣ n) := by
        ext n
        simp [S, avoids, and_assoc, and_left_comm, and_comm]
      rw [hkeep, add_comm]
      exact sum_filter_add_sum_filter_not S (p ∣ ·) _
    have hrem := (mass_mono hm).trans_eq (scale_mass hp' S)
    have hnr : 1 ≤ (p : ℝ) := by exact_mod_cast hp'
    have hpos : 0 ≤ 1 - 1 / (p : ℝ) := sub_nonneg.mpr (div_le_self zero_le_one hnr)
    have hind := ih (fun q hq => hA q (mem_insert_of_mem hq))
    change density A * _ ≤ mass S at hind
    rw [density, prod_insert hp, mul_assoc]
    refine (mul_le_mul_of_nonneg_left hind hpos).trans ?_
    linarith

theorem density_total (Z : ℕ) :
    density Z.primesLE * (harmonic Z : ℝ) ≤ 1 := by
  have hs : (Icc 1 Z).filter (avoids Z.primesLE) ⊆ ({1} : Finset ℕ) := by
    intro n hn
    obtain ⟨h, havoid⟩ := mem_filter.mp hn
    obtain ⟨h1, hnZ⟩ := mem_Icc.mp h
    rw [mem_singleton]
    by_contra hne
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hne
    exact havoid p (Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd h1 hd).trans hnZ, hp⟩) hd
  rw [← mass_Icc]
  exact (sift_mass_lower _ _ (fun _ hp => (Nat.prime_of_mem_primesLE hp).pos)).trans
    ((mass_mono hs).trans_eq (by simp [mass]))

theorem density_exp {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    1 ≤ density S * Real.exp (2 * mass S) := by
  induction S using Finset.induction_on with
  | empty => simp [density, mass]
  | @insert p S hp ih =>
    have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast (hS p (mem_insert_self _ _)).two_le
    have hu : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    have h0 : 0 ≤ 1 / (p : ℝ) := by positivity
    have hi : 1 ≤ (1 - 1 / (p : ℝ)) * Real.exp (2 * (1 / p)) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith))
      nlinarith [mul_nonneg h0 (sub_nonneg.mpr hu)]
    have hs' := ih (fun q hq => hS _ (mem_insert_of_mem hq))
    have hd : density (insert p S) = (1 - 1 / (p : ℝ)) * density S := prod_insert hp
    have hm : mass (insert p S) = 1 / (p : ℝ) + mass S := sum_insert hp
    rw [hd, hm, mul_add, Real.exp_add, mul_mul_mul_comm]
    exact one_le_mul_of_one_le_of_one_le hi hs'

def medium (P Z : ℕ) : Finset ℕ := Z.primesLE \ P.primesLE

theorem mem_medium {P Z p : ℕ} :
    p ∈ medium P Z ↔ p.Prime ∧ P < p ∧ p ≤ Z := by
  simp only [medium, mem_sdiff, Nat.mem_primesLE, not_and]
  constructor
  · rintro ⟨⟨h1,hp⟩,h2⟩
    exact ⟨hp,lt_of_not_ge (fun h => h2 h hp),h1⟩
  · rintro ⟨hp,h2,h1⟩
    exact ⟨⟨h1,hp⟩,fun h => (h2.not_ge h).elim⟩

theorem density_medium {P Z i : ℕ} (hi : 1 ≤ i) (hp : P ≤ 2 ^ i) :
    density (medium P Z) * (harmonic Z : ℝ) ≤ Real.exp 10 * (i : ℝ)^8 := by
  let S := Z.primesLE ∩ P.primesLE
  have h1 : S ⊆ Z.primesLE := inter_subset_left
  have h2 : S ⊆ P.primesLE := inter_subset_right
  have prod : density (medium P Z) * density S = density Z.primesLE := by
    have hdiff : medium P Z = Z.primesLE \ S := (sdiff_inter_self_left _ _).symm
    rw [hdiff]
    exact prod_sdiff h1
  have hs := density_exp (S := S) (fun _ h => Nat.prime_of_mem_primesLE (h2 h))
  have hm : 0 ≤ (harmonic Z : ℝ) := by rw [← mass_Icc]; exact mass_nonneg _
  calc
    _ ≤ density (medium P Z) * (harmonic Z : ℝ) * (density S * Real.exp (2 * mass S)) :=
        le_mul_of_one_le_right (mul_nonneg (density_nonneg _) hm) hs
    _ = density Z.primesLE * (harmonic Z : ℝ) * Real.exp (2 * mass S) := by rw [← prod]; ring
    _ ≤ _ := (mul_le_of_le_one_left (Real.exp_pos _).le (density_total Z)).trans
      (primes_exp_le hi hp h2)

end Odd4.Sieve
