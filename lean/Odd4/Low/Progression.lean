module

public import Odd4.Low.Decay
public import Odd4.Low.WeightedCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Counting returns of an arithmetic progression

The difference of the phases at `n+h` and `n` has linear coefficient
`a*h`, with `a = t/(128 R²)`. For every such `h` we record the nearest
integer `j` to `a*h`, then the displacement from the nearest integer to
`j/a`. These two integers recover `h`.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset

theorem abs_round_le (x : ℝ) : |(round x : ℝ)| ≤ |x| + 1 := by
  calc
    _ = |x - (x - (round x : ℝ))| := by rw [sub_sub_cancel]
    _ ≤ |x| + |x - (round x : ℝ)| := abs_sub _ _
    _ ≤ _ := add_le_add_right ((abs_sub_round _).trans (by norm_num)) _

private theorem cardinal_box_bound {x : ℝ} (hx : 0 ≤ x) :
    ((intBox ⌈x + 1⌉₊).card : ℝ) ≤ 2 * x + 5 := by
  rw [intBox_card]
  push_cast
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ x + 1)]

theorem count_progression {P : Finset ℤ} {a H δ : ℝ}
    (ha : a ≠ 0) (hH : 0 ≤ H) (hδ : 0 ≤ δ)
    (hP : ∀ n ∈ P, |(n : ℝ)| ≤ H ∧ torusDist (a * n) ≤ δ) :
    (P.card : ℝ) ≤ (2 * (|a| * H) + 5) * (2 * (δ / |a|) + 5) := by
  let j (n : ℤ) := round (a * n)
  let l (m : ℤ) := round ((m : ℝ) / a)
  let F (n : ℤ) := (j n, n - l (j n))
  have hj (n : ℤ) (hn : n ∈ P) : j n ∈ intBox ⌈|a| * H + 1⌉₊ := by
    rw [mem_intBox]
    have hb : |(j n : ℝ)| ≤ |a| * H + 1 := by
      refine (abs_round_le (a * n)).trans ?_
      rw [abs_mul]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (hP n hn).1 (abs_nonneg _)) _
    exact_mod_cast (hb.trans (Nat.le_ceil _))
  have hl (n : ℤ) (hn : n ∈ P) : n - l (j n) ∈ intBox ⌈δ / |a| + 1⌉₊ := by
    rw [mem_intBox]
    have hnear : |(n : ℝ) - (j n : ℝ) / a| ≤ δ / |a| := by
      rw [show (n : ℝ) - (j n : ℝ) / a = (a * n - j n) / a by field_simp, abs_div]
      exact div_le_div_of_nonneg_right (hP n hn).2 (abs_nonneg a)
    have hb : |(n : ℝ) - (l (j n) : ℝ)| ≤ δ / |a| + 1 := by
      refine (abs_sub_le _ ((j n : ℝ) / a) _).trans ?_
      exact add_le_add hnear ((abs_sub_round _).trans (by norm_num))
    exact_mod_cast (hb.trans (Nat.le_ceil _))
  have hi : Function.Injective F := by
    intro n m he
    have he₁ : j n = j m := congrArg Prod.fst he
    have he₂ : n - l (j n) = m - l (j m) := congrArg Prod.snd he
    rw [he₁] at he₂
    exact sub_left_injective he₂
  have hc := card_le_card_of_injOn (s := P) (t :=
    intBox ⌈|a| * H + 1⌉₊ ×ˢ intBox ⌈δ / |a| + 1⌉₊) F
      (fun n hn => mem_product.mpr ⟨hj n hn, hl n hn⟩) hi.injOn
  rw [card_product] at hc
  have hc' := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [Nat.cast_mul] at hc'
  exact hc'.trans (mul_le_mul (cardinal_box_bound (by positivity))
    (cardinal_box_bound (by positivity)) (Nat.cast_nonneg _) (by positivity))

private theorem linear_count_nonzero {R : ℕ} (hR : 0 < R) {t : ℤ} (ht : t ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) :
    ((intBox (8 * R) |>.filter fun h : ℤ => R * torusDist (2 * slope R t * h) ≤ k).card : ℝ) ≤
      3000 * (1 + time t / R) * (1 + R / time t) * (k : ℝ) ^ 4 := by
  have ht' := time_pos t
  have ht₀ : (1 : ℝ) ≤ |(t : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |t| by have := abs_pos.mpr ht; omega)
  have ht₁ : |(t : ℝ)| ≤ time t := le_add_of_nonneg_left zero_le_one
  have ht₂ : time t ≤ 2 * |(t : ℝ)| := by unfold time; linarith
  have hr : (0 : ℝ) < R := by exact_mod_cast hR
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ha : 2 * slope R t ≠ 0 := by
    have : (t : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ht
    unfold slope
    positivity
  have habs : |2 * slope R t| = |(t : ℝ)| / (128 * (R : ℝ) ^ 2) := by
    rw [abs_mul, Nat.abs_ofNat, slope, abs_div,
      abs_of_pos (by positivity : 0 < 256 * (R : ℝ) ^ 2)]
    ring
  refine (count_progression (a := 2 * slope R t) (H := 8 * R) (δ := k / R)
    ha (by positivity) (by positivity) ?_).trans ?_
  · intro n hn
    obtain ⟨hbox, hd⟩ := mem_filter.mp hn
    exact ⟨by exact_mod_cast mem_intBox.mp hbox, (le_div_iff₀ hr).mpr (by rwa [mul_comm])⟩
  rw [habs]
  have h1 : 2 * (|(t : ℝ)| / (128 * (R : ℝ) ^ 2) * (8 * R)) + 5 ≤
      5 * (1 + time t / R) := by
    field_simp
    linarith
  have h2 : 2 * ((k : ℝ) / R / (|(t : ℝ)| / (128 * (R : ℝ) ^ 2))) + 5 ≤
      600 * (1 + R / time t) * (k : ℝ) ^ 4 := by
    have ht₃ : 0 < |(t : ℝ)| := zero_lt_one.trans_le ht₀
    have h2' : (k : ℝ) / R / (|(t : ℝ)| / (128 * (R : ℝ) ^ 2)) ≤
        256 * (R / time t) * k := by
      field_simp
      linarith
    have hpow : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hk' (by decide)
    have hnon : 0 ≤ (R : ℝ) / time t := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hpow hnon]
  refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq ?_
  ring

theorem linear_count {R : ℕ} (hR : 0 < R) (t : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    ((intBox (8 * R) |>.filter fun h : ℤ => R * torusDist (2 * slope R t * h) ≤ k).card : ℝ) ≤
      3000 * (1 + time t / R) * (1 + R / time t) * (k : ℝ) ^ 4 := by
  by_cases ht : t = 0
  · subst t
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk₄ : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk'
    refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
    rw [intBox_card, show time 0 = 1 by simp [time], div_one]
    push_cast
    calc
      _ ≤ 3000 * (1 + (R : ℝ)) := by linarith [Nat.cast_nonneg R (α := ℝ)]
      _ ≤ _ := by
        refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hk₄)
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num)
          (le_add_of_nonneg_right (by positivity))) (by positivity)
  · exact linear_count_nonzero hR ht hk

/-- Summation of the correlation estimates after taking one phase difference. -/
theorem sum_corrCut_le {R : ℕ} (hR : 64 ≤ R) (t : ℤ) :
    (∑ h ∈ intBox (8 * R), ‖avgOsc R (corrCut R h) (2 * slope R t * h)‖) ≤
      2 * (3000 * (1 + time t / R) * (1 + R / time t)) * corrCost := by
  have ht := time_pos t
  exact sum_shells (fun h : ℤ => R * torusDist (2 * slope R t * h))
    (fun h => ‖avgOsc R (corrCut R h) (2 * slope R t * h)‖)
    corrCost_pos.le (by positivity) (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (torusDist_nonneg _))
    (fun h _ => corrCut_decay hR h _) (fun _ hk => linear_count (by omega : 0 < R) t hk)

end Odd4.Low
