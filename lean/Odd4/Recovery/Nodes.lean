module

public import Odd4.Recovery.Fibers
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image

/-!
# Choosing interpolation nodes

An integer set of size at least `R/B` in the interval of radius `B*R`
contains many triples with bounded gaps. The first counting argument
translates the points having at most two nearby neighbors by every
integer in `[0,B^4)`. Each integer occurs at most twice. A second
counting argument chooses three nodes separated by at least `R/B^3`.
-/

@[expose] public section

namespace Odd4.Recovery

open Finset

/-- Three abscissas, listed in the order in which they will be used. -/
structure Nodes where
  a : ℤ
  b : ℤ
  c : ℤ
deriving DecidableEq

def Nodes.Distinct (p : Nodes) : Prop := p.a ≠ p.b ∧ p.a ≠ p.c ∧ p.b ≠ p.c

def Nodes.In (p : Nodes) (s : Finset ℤ) : Prop := p.a ∈ s ∧ p.b ∈ s ∧ p.c ∈ s

def Nodes.Short (p : Nodes) (L : ℕ) : Prop :=
  |p.b - p.a| ≤ (L : ℤ) ∧ |p.c - p.a| ≤ (L : ℤ)

def Nodes.Far (p : Nodes) (B R : ℕ) : Prop :=
  Gap B R 3 (p.a - p.b) ∧ Gap B R 3 (p.a - p.c) ∧ Gap B R 3 (p.b - p.c)

variable {B R : ℕ} {s : Finset ℤ}

lemma Nodes.Far.distinct {p : Nodes} (h : p.Far B R) (hR : 0 < R) : p.Distinct :=
  ⟨sub_ne_zero.mp (h.1.ne_zero hR), sub_ne_zero.mp (h.2.1.ne_zero hR),
    sub_ne_zero.mp (h.2.2.ne_zero hR)⟩

/-- Points having at least two other members of `s` at distance at most `L`. -/
def crowded (s : Finset ℤ) (L : ℕ) : Finset ℤ :=
  s.filter (fun x => 2 < (s.filter fun y => |y-x| ≤ (L : ℤ)).card)

lemma crowded_subset (s : Finset ℤ) (L : ℕ) : crowded s L ⊆ s := filter_subset _ _

lemma many_crowded (hB : 8 ≤ B) (hR : B^4 ≤ R) (hs : s ⊆ window (B*R))
    (hd : R ≤ B * s.card) : s.card ≤ 2 * (crowded s (B^4)).card := by
  let bad := s.filter (fun x => ¬ 2 < (s.filter fun y => |y-x| ≤ (↑(B^4 : ℕ) : ℤ)).card)
  let pairs := bad ×ˢ range (B^4)
  let f : ℤ × ℕ → ℤ := fun z => z.1 + z.2
  have hB₁ : 1 ≤ B := by omega
  have hR₁ : 1 ≤ R := (show 1 ≤ B^4 by exact Nat.one_le_pow _ _ hB₁).trans hR
  have hr : R ≤ B * R := Nat.le_mul_of_pos_left R hB₁
  have hmap : ∀ z ∈ pairs, f z ∈ window (2 * (B * R)) := by
    rintro ⟨x,i⟩ hz
    obtain ⟨hx, hi⟩ := mem_product.mp hz
    have hx' := abs_le.mp (mem_window.mp (hs (mem_filter.mp hx).1))
    have hi' := mem_range.mp hi
    rw [mem_window, abs_le]
    change -(↑(2 * (B * R) : ℕ) : ℤ) ≤ x + (i : ℤ) ∧ x + (i : ℤ) ≤ _
    omega
  have hfiber (t : ℤ) : (pairs.filter fun z => f z = t).card ≤ 2 := by
    by_cases hne : (pairs.filter fun z => f z = t).Nonempty
    · obtain ⟨⟨a,i⟩, hz⟩ := hne
      obtain ⟨hz', he⟩ := mem_filter.mp hz
      obtain ⟨ha, hi⟩ := mem_product.mp hz'
      have hsmall := le_of_not_gt (mem_filter.mp ha).2
      apply le_trans _ hsmall
      apply card_le_card_of_injOn Prod.fst
      · rintro ⟨x,j⟩ hx
        obtain ⟨hx', he'⟩ := mem_filter.mp hx
        obtain ⟨hxb, hj⟩ := mem_product.mp hx'
        refine mem_filter.mpr ⟨(mem_filter.mp hxb).1, ?_⟩
        have hi' := mem_range.mp hi
        have hj' := mem_range.mp hj
        dsimp [f] at he he' ⊢
        rw [abs_le]
        have hcast := Nat.cast_pow (α := ℤ) B 4
        omega
      · rintro ⟨x,j⟩ hx ⟨y,k⟩ hy hxy
        have hx' := (mem_filter.mp hx).2
        have hy' := (mem_filter.mp hy).2
        dsimp [f] at hx' hy' hxy
        exact Prod.ext hxy (show j = k by omega)
    · simp [not_nonempty_iff_eq_empty.mp hne]
  have hp := card_le_mul_card_image_of_maps_to hmap 2 (fun t _ => hfiber t)
  unfold pairs at hp
  rw [card_product, card_range, card_window] at hp
  have hbox : 2 * (2 * (B * R)) + 1 ≤ B^2 * R := by
    rw [pow_two, mul_assoc]
    exact le_trans (show 2 * (2 * (B * R)) + 1 ≤ 8 * (B * R) by omega)
      (Nat.mul_le_mul_right _ hB)
  have hbad : 2 * bad.card ≤ s.card := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < B^4 by positivity)
    calc
      2 * bad.card * B^4 = 2 * (bad.card * B^4) := by ring
      _ ≤ 2 * (2 * (B^2 * R)) := Nat.mul_le_mul_left 2 (hp.trans (Nat.mul_le_mul_left 2 hbox))
      _ ≤ 2 * (2 * (B^2 * (B * s.card))) := by gcongr
      _ = 4 * (s.card * B^3) := by ring
      _ ≤ B * (s.card * B^3) := Nat.mul_le_mul_right _ (by omega)
      _ = s.card * B^4 := by ring
  have hc : (crowded s (B^4)).card + bad.card = s.card := card_filter_add_card_filter_not _
  omega

lemma crowded_nodes {L : ℕ} {a : ℤ} (ha : a ∈ crowded s L) :
    ∃ p : Nodes, p.a = a ∧ p.In s ∧ p.Distinct ∧ p.Short L := by
  obtain ⟨has, hc⟩ := mem_filter.mp ha
  let t := s.filter fun y => |y-a| ≤ (L : ℤ)
  have he : 1 < (t.erase a).card := by
    rw [card_erase_of_mem (show a ∈ t from mem_filter.mpr ⟨has, by simp⟩)]
    exact Nat.lt_sub_of_add_lt hc
  obtain ⟨b,hb,c,hc',hbc⟩ := one_lt_card.mp he
  obtain ⟨hba,hbt⟩ := mem_erase.mp hb
  obtain ⟨hca,hct⟩ := mem_erase.mp hc'
  obtain ⟨hbs,hbl⟩ := mem_filter.mp hbt
  obtain ⟨hcs,hcl⟩ := mem_filter.mp hct
  exact ⟨⟨a,b,c⟩, rfl, ⟨has,hbs,hcs⟩, ⟨hba.symm,hca.symm,hbc⟩, ⟨hbl,hcl⟩⟩

private def tripleMap : (ℤ × ℤ × ℤ) ↪ Nodes where
  toFun z := ⟨z.1, z.1 + z.2.1, z.1 + z.2.2⟩
  inj' := by
    rintro ⟨a,b,c⟩ ⟨x,y,z⟩ h
    obtain ⟨rfl, h₁, h₂⟩ := Nodes.mk.inj h
    simp only [add_right_inj] at h₁ h₂
    exact Prod.ext rfl (Prod.ext h₁ h₂)

private def triples (R B : ℕ) : Finset Nodes :=
  ((window (B*R)) ×ˢ window (B^4) ×ˢ window (B^4)).map tripleMap

private lemma mem_triples {p : Nodes} :
    p ∈ triples R B ↔ p.a ∈ window (B*R) ∧ p.Short (B^4) := by
  rw [triples, mem_map]
  constructor
  · rintro ⟨⟨a,u,v⟩, hz, rfl⟩
    obtain ⟨ha,hu,hv⟩ := (show a ∈ window (B*R) ∧ u ∈ window (B^4) ∧ v ∈ window (B^4)
      by simpa only [mem_product] using hz)
    refine ⟨ha, ?_⟩
    change |a + u - a| ≤ _ ∧ |a + v - a| ≤ _
    simpa [mem_window] using And.intro hu hv
  · rintro ⟨ha,hp⟩
    refine ⟨(p.a,p.b-p.a,p.c-p.a), ?_, ?_⟩
    · exact mem_product.mpr ⟨ha, mem_product.mpr
        ⟨mem_window.mpr hp.1, mem_window.mpr hp.2⟩⟩
    · change Nodes.mk p.a (p.a + (p.b - p.a)) (p.a + (p.c - p.a)) = p
      simp

private lemma card_triples (hB : 8 ≤ B) (hR : 1 ≤ R) :
    (triples R B).card ≤ B^12 * R := by
  have h4 : 0 < B^4 := by positivity
  have hw : (window (B^4)).card ≤ B^5 := by
    rw [card_window, pow_succ' B 4]
    exact le_trans (show 2 * B^4 + 1 ≤ 8 * B^4 by omega) (Nat.mul_le_mul_right _ hB)
  rw [triples, card_map, card_product, card_product]
  exact le_trans (Nat.mul_le_mul (card_window_mul (by omega : 3 ≤ B) hR)
    (Nat.mul_le_mul hw hw)) (by ring_nf; exact le_rfl)

/-- A single triple of nearby nodes common to a large subfamily. The
sets of allowed coordinates can be different at every input point. -/
theorem common_nodes {α : Type} {X : Finset α} (hB : 8 ≤ B) (hR : B^4 ≤ R)
    (hX : X.Nonempty) (Y : α → Finset ℤ)
    (hY : ∀ x ∈ X, Y x ⊆ window (B*R))
    (hd : ∀ x ∈ X, R ≤ B * (Y x).card) :
    ∃ (p : Nodes) (X' : Finset α), p.Distinct ∧ p.Short (B^4) ∧ X' ⊆ X ∧
      X.card ≤ B^14 * X'.card ∧ ∀ x ∈ X', p.In (Y x) := by
  classical
  have hR₁ : 1 ≤ R := (show 0 < B^4 by positivity).trans_le hR
  let P (x : α) (p : Nodes) := p.In (Y x) ∧ p.Distinct
  have hmany (x : α) (hx : x ∈ X) : R ≤ B^2 * ((triples R B).filter (P x)).card := by
    have hc : (crowded (Y x) (B^4)).card ≤ ((triples R B).filter (P x)).card := by
      apply le_trans _ (card_image_le (f := Nodes.a))
      apply card_le_card
      intro a ha
      obtain ⟨p,hpa,hp,hpd,hps⟩ := crowded_nodes ha
      exact mem_image.mpr ⟨p, mem_filter.mpr
        ⟨mem_triples.mpr ⟨hY x hx hp.1,hps⟩, hp,hpd⟩, hpa⟩
    refine (hd x hx).trans ?_
    rw [pow_two, mul_assoc]
    exact Nat.mul_le_mul_left B ((many_crowded hB hR (hY x hx) (hd x hx)).trans
      (Nat.mul_le_mul (by omega : 2 ≤ B) hc))
  obtain ⟨p,hp,X',hsub,hcard,hall⟩ :=
    select_common hR₁ hX (card_triples hB hR₁) P hmany
  obtain ⟨x,hx⟩ := nonempty_of_card_bound (card_pos.mpr hX) hcard
  exact ⟨p, X', (hall x hx).2, (mem_triples.mp hp).2, hsub,
    by rw [← pow_add] at hcard; exact hcard, fun x hx => (hall x hx).1⟩

/-- A dense set of integers has a separated triple. -/
theorem far_nodes (hB : 8 ≤ B) (hR : B^4 ≤ R) (hd : R ≤ B * s.card) :
    ∃ p : Nodes, p.In s ∧ p.Far B R := by
  classical
  let close (a : ℤ) := s.filter fun x => ¬ Gap B R 3 (a - x)
  have hb : 0 < B^3 := by positivity
  have h₃ : B^3 ≤ R := loss_le (by omega) (by decide) hR
  have hsmall (a : ℤ) : 3 * (close a).card ≤ s.card := by
    have hcount : (close a).card ≤ (window (R / B^3)).card := by
      apply card_le_card_of_injOn (fun x => a - x)
      · intro x hx
        have hx' := lt_of_not_ge (mem_filter.mp hx).2
        change a-x ∈ window (R / B^3)
        rw [mem_window, ← Int.natCast_natAbs]
        apply Int.ofNat_le.mpr
        apply (Nat.le_div_iff_mul_le hb).mpr
        rw [mul_comm]
        have h : (B : ℤ)^3 * ((a-x).natAbs : ℤ) ≤ R := by
          rw [Int.natCast_natAbs]
          exact hx'.le
        exact_mod_cast h
      · intro x _ y _ hxy
        dsimp at hxy
        omega
    rw [card_window] at hcount
    have hb' : 9 ≤ B^2 := by nlinarith
    apply Nat.le_of_mul_le_mul_right _ hb
    calc
      3 * (close a).card * B^3 ≤ 3 * (2 * (R / B^3) + 1) * B^3 := by gcongr
      _ = 6 * (R / B^3 * B^3) + 3 * B^3 := by ring
      _ ≤ 9 * R := by have := Nat.div_mul_le_self R (B^3); omega
      _ ≤ B^2 * (B * s.card) := Nat.mul_le_mul hb' hd
      _ = s.card * B^3 := by ring
  have hs := nonempty_of_card_bound (lt_of_lt_of_le hb h₃) hd
  obtain ⟨a,ha⟩ := hs
  have hs₀ := card_pos.mpr (show s.Nonempty from ⟨a,ha⟩)
  obtain ⟨b,hb',hba⟩ := exists_mem_notMem_of_card_lt_card
    (show (close a).card < s.card by have := hsmall a; omega)
  obtain ⟨c,hc,hc'⟩ := exists_mem_notMem_of_card_lt_card
    (show (close a ∪ close b).card < s.card by
      have := card_union_le (close a) (close b)
      have := hsmall a
      have := hsmall b
      omega)
  refine ⟨⟨a,b,c⟩, ⟨ha,hb',hc⟩, ?_, ?_, ?_⟩
  · exact of_not_not (fun h => hba (mem_filter.mpr ⟨hb',h⟩))
  · exact of_not_not (fun h => hc' (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hc,h⟩))))
  · exact of_not_not (fun h => hc' (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hc,h⟩))))

lemma card_window_pow (hB : 3 ≤ B) (k : ℕ) :
    (window (B^k)).card ≤ B^(k+1) := by
  have hk : 0 < B^k := by positivity
  rw [card_window, pow_succ']
  exact le_trans (show 2 * B^k + 1 ≤ 3 * B^k by omega) (Nat.mul_le_mul_right _ hB)

lemma Gap.unscale {m k : ℕ} {x : ℤ} (h : Gap (B^m) R k x) : Gap B R (m*k) x := by
  simpa only [Gap, Nat.cast_pow, pow_mul] using h

lemma base_pow (hB : 8 ≤ B) {k : ℕ} (hk : 1 ≤ k) : 8 ≤ B^k :=
  hB.trans (by simpa using pow_le_loss (by omega : 1 ≤ B) hk)

end Odd4.Recovery
