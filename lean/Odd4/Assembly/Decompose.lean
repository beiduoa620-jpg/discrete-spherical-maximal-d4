module

public import Odd4.Assembly.Pieces

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Assembly

/-!
# Small and large output values

On the part above the cap the crude single-denominator bound excludes
every piece of the minimum size required by recovery. Below the cap,
a piece of this size pays for its own estimate from the cardinality
budget. We apply the same decomposition separately to both parts.
-/

open Odd4.Recovery Odd4.Sieve Odd4.Direction Odd4.Low Odd4.Large

variable {R B : ℕ} {A M : ℝ} {n : Point → ℕ} {F : Point → ℝ}
  {E P : Finset Point}

lemma sq_cap (hr : 0 < R) (M : ℝ) :
    cap R M ^ 2 * (R : ℝ) ^ 4 = (R : ℝ) ^ (1/5 : ℝ) * M ^ 2 := by
  have hr' : 0 < (R : ℝ) := by positivity
  have he : (R : ℝ) ^ (1/5 : ℝ) * ((R : ℝ) ^ (19/10 : ℝ)) ^ 2 = (R : ℝ) ^ 4 := by
    rw [← Real.rpow_mul_natCast hr'.le, ← Real.rpow_add hr',
      ← Real.rpow_natCast (R : ℝ) 4]
    norm_num
  rw [← he,cap,div_pow]
  field_simp

theorem sparse_false (hW : WeightLaws Delta.weights A) (h : Ready A R B)
    (hp : R ^ 4 ≤ B * P.card)
    (hx : ∀ x ∈ P, InBox R x)
    (hn : ∀ x ∈ P, Admissible (n x) ∧ R ^ 2 ≤ n x ∧ n x ≤ 4 * R ^ 2)
    (hF : ∀ y, 0 ≤ F y) (hf : ∑ y ∈ pad R, F y ^ 2 ≤ M ^ 2)
    (hm : 0 ≤ M) (hlarge : ∀ x ∈ P, cap R M < avgR (n x) F x) : False := by
  have hr := h.reg.pos
  have hpos := (pow_pos hr 4).trans_le hp
  have hb : 0 < (B : ℝ) := by exact_mod_cast Nat.pos_of_mul_pos_right hpos
  have hne := card_pos.mp (Nat.pos_of_mul_pos_left hpos)
  have hsize : (R : ℝ) ^ 4 ≤ (B : ℝ) * P.card := by exact_mod_cast hp
  have hit : (P.card : ℝ) * cap R M ^ 2 <
      (3 * (J R : ℝ)) ^ 2 * (denominatorCost A ^ 2 * M ^ 2) := by
    have hc : 0 ≤ cap R M := by unfold cap; positivity
    have hlt := sum_lt_sum_of_nonempty hne (f := fun _ => cap R M ^ 2)
      (g := fun x => ‖avg (n x) (toC F) x‖ ^ 2) (fun x hx => by
        rw [norm_avg_real hF]
        exact pow_lt_pow_left₀ (hlarge x hx) hc (by decide))
    rw [sum_const,nsmul_eq_mul] at hlt
    exact hlt.trans_le (local_avg hW h.reg.big hx hn
      (energy_complex (fun y => ⟨hF y,le_rfl⟩) hf))
  have hcl : (B : ℝ) * (P.card * cap R M ^ 2) <
      (R : ℝ) ^ (1/5 : ℝ) * M ^ 2 := by
    refine (mul_lt_mul_of_pos_left hit hb).trans_le ?_
    convert mul_le_mul_of_nonneg_right h.sparse (sq_nonneg M) using 1
    ring
  rw [← sq_cap hr M, ← mul_assoc, mul_comm (cap R M ^ 2)] at hcl
  exact hcl.not_ge (mul_le_mul_of_nonneg_right hsize (sq_nonneg _))

theorem piece_cost (h : Ready A R B) (hp : R ^ 4 ≤ B * P.card) (M : ℝ) :
    4 * (M ^ 2 / (R : ℝ) ^ (1/3000 : ℝ)) ≤
      (4 * (rate R ^ 2 * M ^ 2) / (R : ℝ) ^ 4) * P.card := by
  have hj := J_pos R
  have hr := h.reg.pos
  have hsize : (R : ℝ) ^ 4 ≤ (B : ℝ) * P.card := by exact_mod_cast hp
  have hbound : (B : ℝ) ≤ rate R ^ 2 * (R : ℝ) ^ (1/3000 : ℝ) := by
    calc
      _ = (1 / (J R : ℝ))^2 * ((B : ℝ) * (J R : ℝ) ^ 2) := by field_simp
      _ ≤ rate R ^ 2 * (R : ℝ) ^ (1/3000 : ℝ) := by
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) (rate_ge _) _) h.absorb
          (by positivity) (sq_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (hsize.trans
    (mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg _))) (by positivity)).trans_eq ?_
  field_simp


theorem half_estimate (hW : WeightLaws Delta.weights A) (h : Ready A R B)
    (hE : ∀ x ∈ E, InBox R x)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ R ^ 2 ≤ n x ∧ n x ≤ 4 * R ^ 2)
    (hM : 0 < M) (hF : ∀ y, 0 ≤ F y) (hf : ∑ y ∈ pad R, F y ^ 2 ≤ M ^ 2)
    (hc : (∀ x ∈ E, avgR (n x) F x ≤ cap R M) ∨
      (∀ x ∈ E, cap R M < avgR (n x) F x)) :
    ∑ x ∈ E, remainder R n F M x ^ 2 ≤ (Direction.cost A + 4) * (rate R ^ 2 * M ^ 2) := by
  let K := 4 * (rate R ^ 2 * M ^ 2) / (R : ℝ) ^ 4
  have hk : 0 ≤ K := by unfold K; positivity
  have hp : ∀ P ⊆ E, R ^ 4 ≤ B * P.card → Fits R B P n →
      ∑ x ∈ P, remainder R n F M x ^ 2 ≤ K * P.card := by
    intro P hpe hsize hfit
    have hp' : ∀ x ∈ P, InBox R x := fun x hx => hE x (hpe hx)
    have hn' := fun x (hx : x ∈ P) => hn x (hpe hx)
    rcases hc with hc|hc
    · exact (h.pieces P n hp' hn' hfit F M hM hF hf
        (fun x hx => hc x (hpe hx))).trans (piece_cost h hsize M)
    · exact (sparse_false hW h hsize hp' hn' hF hf hM.le (fun x hx => hc x (hpe hx))).elim
  obtain ⟨Y,hy,hrem,hsum⟩ := decompose h.reg.pos h.recover hE
    (fun x hx => (hn x hx).2.2) (fun x => remainder R n F M x ^ 2) hk hp
  refine hsum.trans ?_
  rw [add_mul]
  apply add_le_add
  · have ht := Direction.estimate hW h.reg (fun x hx => hE x (hy hx))
      (fun x hx => hn x (hy hx)) hrem (energy_complex (fun y => ⟨hF y,le_rfl⟩) hf)
    refine le_trans ?_ ht
    exact sum_le_sum (fun x hx => pow_le_pow_left₀ (remainder_nonneg ..)
      (remainder_le_T h.reg.big (hn x (hy hx)).2.2 hF) _)
  · have hr := h.reg.pos
    have hb : (E.card : ℝ) ≤ (R : ℝ)^4 := by exact_mod_cast box_card hE
    refine (mul_le_mul_of_nonneg_left hb hk).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity)

theorem remainder_sum (hW : WeightLaws Delta.weights A) (h : Ready A R B)
    (hE : ∀ x ∈ E, InBox R x)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ R ^ 2 ≤ n x ∧ n x ≤ 4 * R ^ 2)
    (hM : 0 < M) (hF : ∀ y, 0 ≤ F y) (hf : ∑ y ∈ pad R, F y ^ 2 ≤ M ^ 2) :
    ∑ x ∈ E, remainder R n F M x ^ 2 ≤
      2 * (Direction.cost A + 4) * (rate R ^ 2 * M ^ 2) := by
  let P : Point → Prop := fun x => avgR (n x) F x ≤ cap R M
  classical
  rw [← sum_filter_add_sum_filter_not E P, mul_assoc, two_mul]
  apply add_le_add
  · exact half_estimate hW h (fun x hx => hE x (mem_filter.mp hx).1)
      (fun x hx => hn x (mem_filter.mp hx).1) hM hF hf
      (Or.inl fun _ hx => (mem_filter.mp hx).2)
  · exact half_estimate hW h (fun x hx => hE x (mem_filter.mp hx).1)
      (fun x hx => hn x (mem_filter.mp hx).1) hM hF hf
      (Or.inr fun _ hx => lt_of_not_ge (mem_filter.mp hx).2)


end Odd4.Assembly
