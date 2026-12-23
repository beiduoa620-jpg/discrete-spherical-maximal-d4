module

public import Odd4.Recovery.Nodes

/-!
# Rigidity of the integer values obtained from three anchors

Suppose many positive integers `s` of order `R` carry an integer `K s`
satisfying `K s * s² = A*s + C + E s`, with `A,C = O(B*R²)` and
`E s = O(B*R)`. We prove that many of the integers `K s` vanish.

For a pair of nearby inputs `s,t`, the error in
`(K s - K t)*s*t = (t-s)*A` is of order `R` times a fixed power of `B`.
Two distant pairs with equal gaps and equal integer differences force
that difference to vanish. This bounds `A` and hence all the integers
`K s`. A final comparison at three separated inputs forces a frequently
attained integer value to be zero.
-/

@[expose] public section

namespace Odd4.Recovery

open Finset

structure IntegerGraph (B R : ℕ) (S : Finset ℤ) (K : ℤ → ℤ) (A C : ℤ) : Prop where
  base : 8 ≤ B
  scale : B^160 ≤ R
  dense : R ≤ B * S.card
  pos : ∀ s ∈ S, 0 < s
  upper : ∀ s ∈ S, Size B R 1 1 s
  lower : ∀ s ∈ S, Gap B R 1 s
  boundA : Size B R 1 2 A
  boundC : Size B R 1 2 C
  error : ∀ s ∈ S, Size B R 1 1 (K s * s^2 - A*s - C)

namespace IntegerGraph

variable {B R : ℕ} {S : Finset ℤ} {K : ℤ → ℤ} {A C : ℤ}
variable (h : IntegerGraph B R S K A C)

include h

private lemma hB : 2 ≤ B := le_trans (by decide : 2 ≤ 8) h.base

private lemma hR : 0 < R :=
  (pow_pos (show 0 < B from lt_of_lt_of_le (by decide) h.base) 160).trans_le h.scale

private lemma pair_error {s t : ℤ} (hs : s ∈ S) (ht : t ∈ S)
    (hd : Size B R 4 0 (t-s)) :
    Size B R 10 1 ((K s - K t) * s * t - (t-s)*A) := by
  have he : Size B R 8 3 (((K s - K t) * s * t - (t-s)*A) * s * t) := by
    rw [show ((K s - K t) * s * t - (t-s)*A) * s * t =
        (K s * s^2 - A*s - C) * t^2 - (K t * t^2 - A*t - C) * s^2 +
          C * (t-s) * (t+s) by ring]
    exact (((h.error s hs).mul (h.upper t ht).sq).sub
      ((h.error t ht).mul (h.upper s hs).sq) h.hB).add
        ((h.boundC.mul hd).mul ((h.upper t ht).add (h.upper s hs) h.hB)) h.hB
  exact (h.lower s hs).cancel (n := 1) h.hR ((h.lower t ht).cancel (n := 2) h.hR he)

private lemma pair_diff {s t : ℤ} (hs : s ∈ S) (ht : t ∈ S)
    (hd : Size B R 4 0 (t-s)) : Size B R 13 0 (K s - K t) := by
  have he : Size B R 11 2 ((K s - K t) * s * t) := by
    have h₁ := (h.pair_error hs ht hd).raise h.hR (show 1 ≤ 2 by decide)
    simpa only [sub_add_cancel] using! h₁.add (hd.mul h.boundA) h.hB
  exact (h.lower s hs).cancel (n := 0) h.hR ((h.lower t ht).cancel (n := 1) h.hR he)

/-- Select a gap and an integer difference common to many pairs. -/
private lemma many_pairs :
    ∃ (d k : ℤ) (U : Finset ℤ), d ≠ 0 ∧ R ≤ B^21 * U.card ∧
      ∀ s ∈ U, s ∈ S ∧ s+d ∈ S ∧ Size B R 4 0 d ∧ K s - K (s+d) = k := by
  have hb₃ : 3 ≤ B := le_trans (by decide) h.base
  have hb₁ : 1 ≤ B := le_trans (by decide) h.base
  have h₄ : B^4 ≤ R := loss_le hb₁ (by decide) h.scale
  have hwin : S ⊆ window (B * R) := by
    intro s hs
    simpa only [pow_one] using (h.upper s hs).mem_one
  let T := crowded S (B^4)
  have ht : S.card ≤ 2 * T.card := many_crowded h.base h₄ hwin h.dense
  have ht₀ := nonempty_of_card_bound (card_pos.mpr (nonempty_of_card_bound h.hR h.dense)) ht
  let P (s : ℤ) (z : ℤ × ℤ) :=
    z.1 ≠ 0 ∧ s + z.1 ∈ S ∧ Size B R 4 0 z.1 ∧ K s - K (s + z.1) = z.2
  let V := window (B^4) ×ˢ window (B^13)
  have hv : V.card ≤ B^19 := by
    unfold V
    rw [card_product]
    exact (Nat.mul_le_mul (card_window_pow hb₃ 4)
      (card_window_pow hb₃ 13)).trans (by rw [← pow_add])
  have hchoices (s : ℤ) (hs : s ∈ T) : ∃ z ∈ V, P s z := by
    obtain ⟨p, rfl, hin, hdist, hshort⟩ := crowded_nodes hs
    have hd : Size B R 4 0 (p.b-p.a) := by
      simpa only [Size, pow_zero, mul_one, Nat.cast_pow] using hshort.1
    refine ⟨(p.b-p.a, K p.a - K p.b), mem_product.mpr
      ⟨hd.mem, (h.pair_diff hin.1 hin.2.1 hd).mem⟩, ?_⟩
    simpa only [P, add_sub_cancel, add_sub_cancel_left] using
      (show p.b-p.a ≠ 0 ∧ p.b ∈ S ∧ Size B R 4 0 (p.b-p.a) ∧ K p.a-K p.b = K p.a-K p.b
        from ⟨sub_ne_zero.mpr hdist.1.symm,hin.2.1,hd,rfl⟩)
  obtain ⟨⟨d,k⟩, _, U, hsub, hu, hall⟩ := select_label ht₀ hv P hchoices
  obtain ⟨s, hs⟩ := nonempty_of_card_bound (card_pos.mpr ht₀) hu
  refine ⟨d,k,U,(hall s hs).1, ?_, fun s hs =>
    ⟨crowded_subset _ _ (hsub hs), (hall s hs).2⟩⟩
  calc
    R ≤ B * S.card := h.dense
    _ ≤ B * (B * (B^19 * U.card)) := Nat.mul_le_mul_left _
      (ht.trans (Nat.mul_le_mul h.hB hu))
    _ = B^21 * U.card := by ring

/-- Comparing the selected pairs at two separated inputs determines
that their common integer difference is zero. -/
private lemma improved_A : Size B R 10 1 A := by
  obtain ⟨d,k,U,hd,hu,hall⟩ := h.many_pairs
  have hb₁ : 1 ≤ B := le_trans (by decide) h.base
  have hscale : (B^21)^4 ≤ R := by
    rw [← pow_mul]
    exact loss_le hb₁ (by decide) h.scale
  obtain ⟨p, hp, hfar⟩ := far_nodes (base_pow h.base (by decide)) hscale hu
  have hpair (s : ℤ) (hs : s ∈ U) :
      Size B R 10 1 (k * s * (s + d) - d*A) := by
    obtain ⟨hs, ht, hgap, hk⟩ := hall s hs
    have he := h.pair_error hs ht (by simpa using hgap)
    rw [hk, add_sub_cancel_left] at he
    exact he
  have hdist : Gap B R 63 (p.a - p.b) := hfar.1.unscale
  have hsum : Gap B R 1 (p.a + d + p.b) := by
    obtain ⟨_, ht, _⟩ := hall p.a hp.1
    have ht₀ := h.pos _ ht
    have hb₀ := h.pos _ (hall p.b hp.2.1).1
    refine (h.lower _ ht).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [abs_of_pos ht₀, abs_of_pos (add_pos ht₀ hb₀)]
    exact le_add_of_nonneg_right hb₀.le
  have he : Size B R 11 1 (k * (p.a - p.b) * (p.a + d + p.b)) := by
    rw [show k * (p.a - p.b) * (p.a + d + p.b) =
      (k * p.a * (p.a + d) - d*A) - (k * p.b * (p.b + d) - d*A) by ring]
    exact (hpair _ hp.1).sub (hpair _ hp.2.1) h.hB
  have hk : k = 0 :=
    hdist.force_zero (k := 12) (loss_lt h.hB (by decide) h.scale)
      (hsum.cancel (n := 0) h.hR he)
  have ha := hpair _ hp.1
  rw [hk, zero_mul, zero_mul, zero_sub, mul_comm d] at ha
  exact Size.of_mul (by simpa only [neg_neg] using ha.neg) hd

private lemma value_bound (s : ℤ) (hs : s ∈ S) : Size B R 15 0 (K s) := by
  have he : Size B R 13 2 (K s * s * s) := by
    have h₁ := (h.error s hs).raise h.hR (show 1 ≤ 2 by decide)
    rw [show K s * s * s = ((K s * s^2 - A*s - C) + A*s) + C by ring]
    exact (h₁.add (h.improved_A.mul (h.upper s hs)) h.hB).add h.boundC h.hB
  exact (h.lower s hs).cancel (n := 0) h.hR ((h.lower s hs).cancel (n := 1) h.hR he)

/-- Many of the integer values vanish. -/
theorem many_zeros : ∃ T : Finset ℤ, T ⊆ S ∧ S.card ≤ B^16 * T.card ∧ ∀ s ∈ T, K s = 0 := by
  have hs := nonempty_of_card_bound h.hR h.dense
  have hb₁ : 1 ≤ B := le_trans (by decide) h.base
  have hv := card_window_pow (le_trans (by decide : 3 ≤ 8) h.base) 15
  obtain ⟨k, _, T, hsub, ht, hkt⟩ := select_label hs hv (fun s k => K s = k)
    (fun s hs => ⟨K s, (h.value_bound s hs).mem, rfl⟩)
  have hd : R ≤ B^17 * T.card := by
    refine h.dense.trans ((Nat.mul_le_mul_left _ ht).trans ?_)
    apply le_of_eq
    ring
  have hscale : (B^17)^4 ≤ R := by
    rw [← pow_mul]
    exact loss_le hb₁ (by decide) h.scale
  obtain ⟨p, hp, hfar⟩ := far_nodes (base_pow h.base (by decide)) hscale hd
  have he (s : ℤ) (hs : s ∈ T) : Size B R 1 1 (k * s^2 - A*s - C) :=
    hkt s hs ▸ h.error s (hsub hs)
  have ha := h.upper p.a (hsub hp.1)
  have hb := h.upper p.b (hsub hp.2.1)
  have hc := h.upper p.c (hsub hp.2.2)
  have hdet : Size B R 5 2 (k * (p.a-p.b) * (p.a-p.c) * (p.b-p.c)) := by
    rw [show k * (p.a-p.b) * (p.a-p.c) * (p.b-p.c) =
        (k * p.a^2 - A*p.a - C) * (p.b-p.c) +
        (k * p.b^2 - A*p.b - C) * (p.c-p.a) +
        (k * p.c^2 - A*p.c - C) * (p.a-p.b) by ring]
    exact (((he _ hp.1).mul (hb.sub hc h.hB)).add
      ((he _ hp.2.1).mul (hc.sub ha h.hB)) h.hB).add
      ((he _ hp.2.2).mul (ha.sub hb h.hB)) h.hB
  have h₁ := hfar.2.2.unscale.cancel (n := 1) h.hR hdet
  have h₂ := hfar.2.1.unscale.cancel (n := 0) h.hR h₁
  have hk : k = 0 := hfar.1.unscale.force_zero (k := 107)
    (loss_lt h.hB (by decide) h.scale) h₂
  exact ⟨T,hsub,ht,fun t ht => (hkt t ht).trans hk⟩

end IntegerGraph
end Odd4.Recovery
