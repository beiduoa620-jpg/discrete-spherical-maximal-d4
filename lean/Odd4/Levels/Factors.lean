module

public import Odd4.DivisorBound
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Data.Nat.GCD.BigOperators

/-!
# A squarefree divisor and a square times a cube

For a fixed integer D, the primes dividing q exactly once and avoiding D
form the chosen squarefree divisor. The remaining factor has the form a b² c³
with a dividing D. Counting b and c separately will suffice for all exceptional
sets, including the collisions of distinct polynomial values.
-/

@[expose] public section

noncomputable section

namespace Odd4.Levels

open Finset

/-- Arithmetic decomposition used in both polynomial branches. -/
structure Factors (D q : ℕ) where
  primes : Finset ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  divides : a ∣ D
  factor : q = (∏ p ∈ primes, p) * (a * b ^ 2 * c ^ 3)
  good : ∀ p ∈ primes, p.Prime ∧ ¬ p ∣ D ∧ p.Coprime (a * b ^ 2 * c ^ 3)

namespace Factors

variable {D q p : ℕ}

def modulus (s : Factors D q) : ℕ := ∏ p ∈ s.primes, p

def rest (s : Factors D q) : ℕ := s.a * s.b ^ 2 * s.c ^ 3

theorem split (s : Factors D q) : q = s.modulus * s.rest := s.factor

theorem modulus_dvd (s : Factors D q) : s.modulus ∣ q := ⟨s.rest, s.split⟩

theorem rest_dvd (s : Factors D q) : s.rest ∣ q := ⟨s.modulus, s.split.trans (mul_comm _ _)⟩

theorem a_dvd (s : Factors D q) : s.a ∣ q :=
  dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) s.rest_dvd

theorem square_dvd (s : Factors D q) : s.b ^ 2 ∣ q :=
  dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) s.rest_dvd

theorem cube_dvd (s : Factors D q) : s.c ^ 3 ∣ q :=
  dvd_trans (dvd_mul_left _ _) s.rest_dvd

theorem prime_dvd (s : Factors D q) (hp : p ∈ s.primes) : p ∣ q :=
  (dvd_prod_of_mem (fun p ↦ p) hp).trans s.modulus_dvd

theorem rest_mul (s : Factors D q) (hp : Nat.Prime p) (h : ¬p ∣ q) (e : ℕ)
    (a b c : ℕ) (hd : a ∣ D) (he : a * b ^ 2 * c ^ 3 = p ^ e * s.rest) :
    Nonempty (Factors D (p ^ e * q)) := by
  refine ⟨⟨s.primes,a,b,c,hd,?_,?_⟩⟩
  · rw [he, ← show s.modulus = (∏ r ∈ s.primes, r) from rfl]
    exact (congrArg (fun z ↦ p ^ e * z) s.split).trans (mul_left_comm _ _ _)
  · intro r hr
    obtain ⟨h₁,h₂,h₃⟩ := s.good r hr
    have hrp : r ≠ p := fun z ↦ h (z ▸ s.prime_dvd hr)
    rw [he]
    exact ⟨h₁,h₂,(((Nat.coprime_primes h₁ hp).mpr hrp).pow_right e).mul_right h₃⟩

theorem exists_factorization (D q : ℕ) : Nonempty (Factors D q) := by
  induction q using Nat.recOnPrimePow with
  | zero => exact ⟨⟨∅,1,0,1,one_dvd _, by simp, by simp⟩⟩
  | one => exact ⟨⟨∅,1,1,1,one_dvd _, by simp, by simp⟩⟩
  | prime_pow_mul q p e hp hn he ih =>
    obtain ⟨s⟩ := ih
    by_cases he1 : e = 1
    · subst e
      by_cases hD : p ∣ D
      · have hpa : p.Coprime s.a :=
          hp.coprime_iff_not_dvd.mpr (fun h ↦ hn (h.trans s.a_dvd))
        refine s.rest_mul hp hn 1 (p*s.a) s.b s.c (hpa.mul_dvd_of_dvd_of_dvd hD s.divides) ?_
        unfold rest
        ring
      · have hnot : p ∉ s.primes := fun h ↦ hn (s.prime_dvd h)
        refine ⟨⟨insert p s.primes,s.a,s.b,s.c,s.divides,?_,?_⟩⟩
        · rw [pow_one, prod_insert hnot, mul_assoc]
          exact congrArg (p * ·) s.factor
        · intro r hr
          rcases mem_insert.mp hr with rfl | hr
          · exact ⟨hp,hD,hp.coprime_iff_not_dvd.mpr (fun h ↦ hn (h.trans s.rest_dvd))⟩
          · exact s.good r hr
    · obtain ⟨i,j,hij⟩ : ∃ i j : ℕ, i*2 + j*3 = e := by
        by_cases h : e % 2 = 0
        · exact ⟨e/2,0,by omega⟩
        · exact ⟨(e-3)/2,1,by omega⟩
      refine s.rest_mul hp hn e s.a (p^i*s.b) (p^j*s.c) s.divides ?_
      unfold rest
      rw [← hij, pow_add, pow_mul, pow_mul]
      ring

/-- The number of selected primes only costs a power of the divisor count. -/
theorem prime_product_divisors (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, p).divisors.card = 2 ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hp' := hs p (mem_insert_self _ _)
    have hS (r : ℕ) (hr : r ∈ S) := hs r (mem_insert_of_mem hr)
    have hc : p.Coprime (∏ r ∈ S, r) :=
      Nat.coprime_prod_right_iff.mpr fun r hr ↦
        (Nat.coprime_primes hp' (hS r hr)).mpr (fun h ↦ hp (h.symm ▸ hr))
    rw [prod_insert hp, hc.card_divisors_mul, ih hS, card_insert_of_notMem hp, pow_succ',
      hp'.divisors, card_insert_of_notMem (by simp [Ne.symm hp'.ne_one]), card_singleton]

theorem count_primes (s : Factors D q) (hq : 0 < q) : 2 ^ s.primes.card ≤ q.divisors.card := by
  rw [← prime_product_divisors s.primes (fun _ hp ↦ (s.good _ hp).1)]
  exact card_le_card (Nat.divisors_subset_of_dvd hq.ne' s.modulus_dvd)

end Factors

def factors (D q : ℕ) : Factors D q := Classical.choice (Factors.exists_factorization D q)

end Odd4.Levels
