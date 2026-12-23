module

public import Odd4.Direction.Slices
public import Odd4.Large.LocalSums

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Direction

/-!
# The large-denominator estimate at removable centres

We split off a common exceptional set first. Among the remaining
denominators the row-dependent exceptional set has small reciprocal
mass in every row. For all other pairs of denominators and centres the
hyperplane estimate saves the reciprocal of a selected prime in energy.
-/

open Odd4.Recovery Odd4.Sieve Odd4.Low Odd4.Large

variable {R q : ℕ} {W : Weights} {A M : ℝ} {n r : Point → ℕ}
  {E : Finset Point} {f : Point → ℂ} {S : Finset ℕ} {v : Point → Point}

theorem retained_D (hW : WeightLaws W A) (h : Regular R)
    (hE : ∀ x ∈ E, InBox R x)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ R ^ 2 ≤ n x ∧ n x ≤ 4 * R ^ 2)
    (hw : ∀ x ∈ E, Normal R (H R) (future E r x) n x (v x))
    (hf : (∑ y ∈ pad R, ‖f y‖ ^ 2) ≤ M ^ 2)
    (hq : q ∈ band R) (hgood : q ∉ excluded R) :
    ∑ x ∈ retained R E n r v q, ‖D W R q (n x) f x‖ ^ 2 ≤
      (1 / (q : ℝ)) ^ 2 * ((32 * transferCost A ^ 2) / (J R : ℝ) ^ 4 * M ^ 2) := by
  obtain ⟨p,L,hs⟩ := exists_split ⟨hq,hgood⟩
  have hq' := mem_band.mp hq
  have hq0 : 0 < q := (Nat.zero_le _).trans_lt hq'.1
  have : NeZero q := ⟨hq0.ne'⟩
  have hx : retained R E n r v q ⊆ E := filter_subset ..
  have hb := retained_block h hE hw hs f hf
  refine (transfer hW h.big hq'.1 hq'.2 (fun x hy => hE x (hx hy))
    (fun x hy => hn x (hx hy)) hb).trans ?_
  have hj := J_pos R
  calc
    _ ≤ (transferCost A * (J R : ℝ) ^ 24 / q) ^ 2 *
        (32 / (J R : ℝ) ^ 52 * M ^ 2) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_right₀ (J_ge _) (by decide))) (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by field_simp

theorem masked_D (hW : WeightLaws W A) (h : Regular R)
    (hE : ∀ x ∈ E, InBox R x)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ R ^ 2 ≤ n x ∧ n x ≤ 4 * R ^ 2)
    (hw : ∀ x ∈ E, Normal R (H R) (future E r x) n x (v x))
    (hf : (∑ y ∈ pad R, ‖f y‖ ^ 2) ≤ M ^ 2)
    (hs : S ⊆ band R) :
    ∑ x ∈ E, ‖∑ q ∈ S with q ∈ mask R E n r v x, D W R q (n x) f x‖ ^ 2 ≤
      252 * denominatorCost A ^ 2 * (rate R ^ 2 * M ^ 2) := by
  have hs' := hs.trans (band_subset R)
  have hj := J_pos R
  have hb (x : Point) (hx : x ∈ E) :
      mass (S.filter (· ∈ mask R E n r v x)) ≤ 84 / (J R : ℝ) ^ 3 := by
    have hsub : S.filter (· ∈ mask R E n r v x) ⊆ mask R E n r v x :=
      fun _ h => (mem_filter.mp h).2
    exact ((mass_mono hsub).trans ((hw x hx).exceptional_mass h)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ (J_ge _) (by decide)))
  refine (sum_rows E S (fun q hq => (mem_Icc.mp (hs' hq)).1)
    (fun x => S.filter (· ∈ mask R E n r v x)) (fun q x => D W R q (n x) f x)
    (fun _ _ => filter_subset ..) (by positivity) hb
    (K := denominatorCost A ^ 2 * M ^ 2) ?_).trans ?_
  · intro q hq
    have h1 := mem_Icc.mp (hs' hq)
    apply le_trans _ (local_D hW h.big h1.1 h1.2 hE hn hf)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)
  · calc
      _ ≤ 84 / (J R : ℝ) ^ 3 *
          (3 * J R * (denominatorCost A ^ 2 * M ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          ((mass_mono hs').trans (mass_total h.pos)) (by positivity)) (by positivity)
      _ = 252 * denominatorCost A ^ 2 * ((1 / (J R : ℝ)) ^ 2 * M ^ 2) := by field_simp; ring
      _ ≤ _ := by gcongr; exact rate_ge _


theorem retained_sum (hW : WeightLaws W A) (h : Regular R)
    (hE : ∀ x ∈ E, InBox R x)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ R ^ 2 ≤ n x ∧ n x ≤ 4 * R ^ 2)
    (hw : ∀ x ∈ E, Normal R (H R) (future E r x) n x (v x))
    (hf : (∑ y ∈ pad R, ‖f y‖ ^ 2) ≤ M ^ 2)
    (hs : S ⊆ band R) (hg : ∀ q ∈ S, q ∉ excluded R) :
    ∑ x ∈ E, ‖∑ q ∈ S with q ∉ mask R E n r v x, D W R q (n x) f x‖ ^ 2 ≤
      288 * transferCost A ^ 2 * (rate R ^ 2 * M ^ 2) := by
  have hs' := hs.trans (band_subset R)
  have hj := J_pos R
  have hm := (mass_mono hs').trans (mass_total h.pos)
  refine (sum_rows E S (fun q hq => (mem_Icc.mp (hs' hq)).1)
    (fun x => S.filter (· ∉ mask R E n r v x)) (fun q x => D W R q (n x) f x)
    (fun _ _ => filter_subset ..) (mass_nonneg S)
    (fun _ _ => mass_mono (filter_subset ..))
    (K := 32 * transferCost A ^ 2 / (J R : ℝ) ^ 4 * M ^ 2) ?_).trans ?_
  · intro q hq
    have he : E.filter (fun x => q ∈ S.filter (· ∉ mask R E n r v x)) =
        retained R E n r v q := by
      ext x
      simp only [retained,mem_filter,hq,true_and]
    rw [he]
    exact retained_D hW h hE hn hw hf (hs hq) (hg q hq)
  · rw [← mul_assoc, ← sq]
    calc
      _ ≤ (3 * (J R : ℝ)) ^ 2 *
          (32 * transferCost A ^ 2 / (J R : ℝ) ^ 4 * M ^ 2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mass_nonneg _) hm _) (by positivity)
      _ = 288 * transferCost A ^ 2 * ((1 / (J R : ℝ)) ^ 2 * M ^ 2) := by field_simp; ring
      _ ≤ _ := by gcongr; exact rate_ge _

theorem split_sum (E : Finset Point) (S : Finset ℕ) (P : Point → ℕ → Prop)
    [∀ x, DecidablePred (P x)] (g : ℕ → Point → ℂ) :
    ∑ x ∈ E, ‖∑ q ∈ S, g q x‖ ^ 2 ≤ 2 *
      ((∑ x ∈ E, ‖∑ q ∈ S with P x q, g q x‖ ^ 2) +
       (∑ x ∈ E, ‖∑ q ∈ S with ¬P x q, g q x‖ ^ 2)) := by
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro x _
  have he := sum_filter_add_sum_filter_not S (P x) (fun q => g q x)
  rw [← he]
  exact two_term_bound _ _

def cost (A : ℝ) : ℝ :=
  2 * ((missCost + 3) ^ 2 * denominatorCost A ^ 2 +
    2 * (252 * denominatorCost A ^ 2 + 288 * transferCost A ^ 2))

lemma cost_nonneg (A : ℝ) : 0 ≤ cost A := by unfold cost; positivity

lemma keep_subset (S B : Finset ℕ) : S.filter (· ∈ B) ⊆ B :=
  fun _ h => (mem_filter.mp h).2

theorem estimate (hW : WeightLaws W A) (h : Regular R)
    (hE : ∀ x ∈ E, InBox R x)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ R ^ 2 ≤ n x ∧ n x ≤ 4 * R ^ 2)
    (hrem : Removable R E n) (hf : (∑ y ∈ pad R, ‖f y‖ ^ 2) ≤ M ^ 2) :
    ∑ x ∈ E, ‖T W R (n x) f x‖ ^ 2 ≤ cost A * (rate R ^ 2 * M ^ 2) := by
  obtain ⟨r,v,hw⟩ := normal_field h hrem
  let g : ℕ → Point → ℂ := fun q x => D W R q (n x) f x
  let B := (band R).filter (· ∈ excluded R)
  let S := (band R).filter (· ∉ excluded R)
  have hs : S ⊆ band R := filter_subset ..
  have hg : ∀ q ∈ S, q ∉ excluded R := fun _ hq => (mem_filter.mp hq).2
  have hb : B ⊆ band R := filter_subset ..
  have hmass : mass B ≤ (missCost + 3) * rate R :=
    (mass_mono (keep_subset (band R) (excluded R))).trans h.excluded_le
  have hbad : ∑ x ∈ E, ‖∑ q ∈ B, g q x‖ ^ 2 ≤
      ((missCost + 3) ^ 2 * denominatorCost A ^ 2) * (rate R ^ 2 * M ^ 2) := by
    refine (local_sum hW h.big (hb.trans (band_subset R)) hE hn hf).trans ?_
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mass_nonneg _) hmass 2)
      (by positivity : (0 : ℝ) ≤ denominatorCost A ^ 2 * M ^ 2)).trans_eq ?_
    ring
  have hother := (split_sum E S (fun x q => q ∈ mask R E n r v x) g).trans
    (mul_le_mul_of_nonneg_left (add_le_add (masked_D hW h hE hn hw hf hs)
      (retained_sum hW h hE hn hw hf hs hg)) (by norm_num))
  refine (split_sum E (band R) (fun _ q => q ∈ excluded R) g).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add hbad hother)
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  unfold cost
  ring


end Odd4.Direction
