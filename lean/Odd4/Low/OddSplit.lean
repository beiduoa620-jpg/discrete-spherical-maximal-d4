module

public import Odd4.Low.OrderRows
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Indexing the multiples of a fixed denominator

Write `q/s = 2^k*d` with `d` odd. The arbitrary upper bound `M` on
`D` permits a single common range for `k` while the scale varies.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset Odd4.Finite

theorem two_pow_odd_unique {k l d e : ℕ} (hd : Odd d) (he : Odd e)
    (h : 2 ^ k * d = 2 ^ l * e) : k = l ∧ d = e := by
  have aux {i j m n : ℕ} (hm : Odd m) (heq : 2 ^ i * m = 2 ^ j * n) : j ≤ i := by
    by_contra! hlt
    have hdiv : 2 ^ (i + 1) ∣ 2 ^ i * m :=
      heq.symm ▸ (Nat.pow_dvd_pow 2 hlt).trans (Nat.dvd_mul_right _ n)
    rw [pow_succ, Nat.mul_dvd_mul_iff_left (by positivity)] at hdiv
    obtain ⟨x, hx⟩ := hm
    omega
  have hkl : k = l := le_antisymm (aux he h.symm) (aux hd h)
  subst l
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity) h⟩

def oddLifts (s D k : ℕ) : Finset ℕ :=
  (Icc 1 (D / s)).filter fun d => Odd d ∧ s * (2 ^ k * d) ≤ D

theorem mem_oddLifts {s D k d : ℕ} (hs : 0 < s) :
    d ∈ oddLifts s D k ↔ Odd d ∧ s * (2 ^ k * d) ≤ D := by
  rw [oddLifts, mem_filter, and_iff_right_of_imp]
  rintro ⟨hd, hD⟩
  have hd' : 1 ≤ d := by obtain ⟨x, hx⟩ := hd; omega
  refine mem_Icc.mpr ⟨hd', (Nat.le_div_iff_mul_le hs).mpr ?_⟩
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_left s (Nat.le_mul_of_pos_left d (by positivity))).trans hD

theorem sum_multiples_odd {s D M : ℕ} (hs : 0 < s) (hM : D ≤ M) (f : ℕ → ℂ) :
    (∑ q ∈ Icc 1 D with s ∣ q, f q) =
      ∑ k ∈ range (M + 1), ∑ d ∈ oddLifts s D k, f (s * (2 ^ k * d)) := by
  symm
  rw [sum_sigma']
  refine sum_bij (fun p _ => s * (2 ^ p.1 * p.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    obtain ⟨hd, he⟩ := (mem_oddLifts hs).mp (mem_sigma.mp hp).2
    have hd' : 0 < p.2 := by obtain ⟨x, hx⟩ := hd; omega
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hs (Nat.mul_pos (by positivity) hd'), he⟩, Nat.dvd_mul_right _ _⟩
  · rintro ⟨k, d⟩ hp ⟨l, e⟩ hp' he
    have hd := ((mem_oddLifts hs).mp (mem_sigma.mp hp).2).1
    have he' := ((mem_oddLifts hs).mp (mem_sigma.mp hp').2).1
    obtain ⟨hkl, hde⟩ := two_pow_odd_unique hd he' (Nat.eq_of_mul_eq_mul_left hs he)
    exact Sigma.ext hkl (heq_of_eq hde)
  · intro q hq
    obtain ⟨hq', m, rfl⟩ := mem_filter.mp hq
    obtain ⟨hm, hD⟩ := mem_Icc.mp hq'
    have hm' : m ≠ 0 := by intro hz; simp [hz] at hm
    obtain ⟨k, d, hd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm'
    have hd' : 0 < d := by obtain ⟨x, hx⟩ := hd; omega
    have hk : k < M + 1 := by
      have ht : k < 2 ^ k := Nat.lt_two_pow_self
      exact Nat.lt_succ_of_le (ht.le.trans ((Nat.le_mul_of_pos_right _ hd').trans
        ((Nat.le_mul_of_pos_left _ hs).trans (hD.trans hM))))
    exact ⟨⟨k, d⟩, mem_sigma.mpr ⟨mem_range.mpr hk, (mem_oddLifts hs).mpr ⟨hd, hD⟩⟩, rfl⟩

theorem orderRows_split {s D M : ℕ} [NeZero s] (hM : D ≤ M) (z : Exact s → ℂ) (n : ℕ) :
    orderRows z n D = ∑ k ∈ range (M + 1), ∑ d ∈ oddLifts s D k,
      denomRow z n (s * (2 ^ k * d)) :=
  sum_multiples_odd (Nat.pos_of_ne_zero (NeZero.ne s)) hM (denomRow z n)

theorem exists_odd_rows {s v : ℕ} [NeZero s] [NeZero v]
    (j k : ℕ) (hv : Odd v) (hs : s = 2 ^ j * v) :
    ∃ a : Exact s → Vec (2 ^ (j + k)), ∃ b : Exact s → Vec v,
      ∀ (z : Exact s → ℂ) (n d : ℕ), Odd d →
        denomRow z n (s * (2 ^ k * d)) = liftRow a b z n d := by
  have hd : s ∣ 2 ^ (j + k) * v := ⟨2 ^ k, by rw [hs, pow_add]; ring⟩
  obtain ⟨a, b, hab⟩ := denomRow_lift hv (j + k) hd
  refine ⟨a, b, fun z n d h => ?_⟩
  have he : s * (2 ^ k * d) = 2 ^ (j + k) * (v * d) := by rw [hs, pow_add]; ring
  rw [he, hab z n d h]

theorem oddLifts_bound {s v D : ℕ} (j k : ℕ) (hv : Odd v) :
    ∀ d ∈ oddLifts s D k, Odd d ∧ d ≤ D / s ∧ (2 ^ (j + k)).Coprime (v * d) := by
  intro d hd
  obtain ⟨he, hodd, _⟩ := mem_filter.mp hd
  exact ⟨hodd, (mem_Icc.mp he).2, two_pow_lifts_coprime _ hv hodd⟩

theorem sum_two_neg_pow_le (M : ℕ) :
    ∑ k ∈ range M, (1 / 2 : ℝ) ^ k ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  rw [div_le_iff_of_neg (by norm_num : (1 / 2 : ℝ) - 1 < 0)]
  linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M by positivity]

theorem sum_inverse_two_mul {s v : ℕ} [NeZero v] (j M : ℕ) (hs : s = 2 ^ j * v) :
    ∑ k ∈ range M, 1 / ((↑(2 ^ (j + k) : ℕ) : ℝ) * v) ≤ 2 / (s : ℝ) := by
  have he (k : ℕ) : 1 / ((↑(2 ^ (j + k) : ℕ) : ℝ) * v) = (1 / 2 : ℝ) ^ k / s := by
    rw [hs]
    push_cast
    rw [pow_add, div_pow, one_pow]
    ring
  simp only [he, ← sum_div]
  exact div_le_div_of_nonneg_right (sum_two_neg_pow_le M) (Nat.cast_nonneg _)

end Odd4.Low
