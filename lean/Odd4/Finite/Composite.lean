module

public import Odd4.Finite.Join
public import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Simultaneous modulation at all selected primes

An auxiliary graph is assembled modulo the product d. The induction gives
one factor of Word.cost 81 for each prime and a bijection between the
modulation parameters. In particular a single congruence modulo d is exactly
the conjunction of the component congruences.
-/

@[expose] public section

noncomputable section

namespace Odd4.Finite

open Finset ZMod

theorem prime_coprime_prod {p : ℕ} {S : Finset ℕ} (hp : p.Prime) (hn : p ∉ S)
    (hS : ∀ r ∈ S, Nat.Prime r) : p.Coprime (∏ r ∈ S, r) :=
  Nat.coprime_prod_right_iff.mpr fun r hr ↦
    (Nat.coprime_primes hp (hS r hr)).mpr (fun e ↦ hn (e.symm ▸ hr))

/-- Equality of residues modulo the product is detected at its prime factors. -/
theorem prime_ext {d : ℕ} [NeZero d] (S : Finset ℕ) (hd : d = ∏ p ∈ S, p)
    (hS : ∀ p ∈ S, Nat.Prime p) {a b : ZMod d}
    (he : ∀ p ∈ S, (ZMod.cast a : ZMod p) = ZMod.cast b) : a = b := by
  induction S using Finset.induction_on generalizing d with
  | empty =>
    rw [prod_empty] at hd
    subst d
    exact Subsingleton.elim _ _
  | @insert p S hp ih =>
    have hp' := hS p (mem_insert_self _ _)
    have hs (r : ℕ) (hr : r ∈ S) := hS r (mem_insert_of_mem hr)
    have h := prime_coprime_prod hp' hp hs
    rw [prod_insert hp] at hd
    subst d
    let : NeZero (∏ r ∈ S, r) := ⟨right_ne_zero_of_mul (NeZero.ne (p * ∏ r ∈ S, r))⟩
    apply (ZMod.chineseRemainder h).injective
    rw [crt_apply, crt_apply]
    refine Prod.ext (he p (mem_insert_self _ _)) ?_
    apply ih rfl hs
    intro r hr
    have hr' : r ∣ ∏ s ∈ S, s := dvd_prod_of_mem _ hr
    rw [cast_twice hr' (dvd_mul_left _ p), cast_twice hr' (dvd_mul_left _ p)]
    exact he r (mem_insert_of_mem hr)

@[simp] theorem ram_one (z : ZMod 1) : ram z = 1 := by
  rw [Subsingleton.elim z (0 : ZMod 1)]
  simp [ram]

theorem graph_one (P : Vec 1 → ZMod 1) : graph P = 1 := by
  ext x y
  simp [graph, Matrix.one_apply, Subsingleton.elim x y]

theorem dominated_one (P : Vec 1 → ZMod 1) (k : ℕ) :
    Dominated ((star (graph P) * graph P)^k) (modulation P) 1 := by
  intro H
  refine ⟨1, (unitary _).one_mem, ?_⟩
  have h (t : ZMod 1) : modulation P t = 1 := by
    rw [Subsingleton.elim t 0, modulation_zero]
  simp only [h, graph_one, star_one, one_mul, one_pow, ZMod.card, Nat.cast_one,
    sum_const, card_univ, nsmul_eq_mul, le_refl]

/-- Compatibility of a graph with its prescribed reductions. -/
def Joint {d : ℕ} (S : Finset ℕ) (P : ∀ p : ℕ, Vec p → ZMod p) (Q : Vec d → ZMod d) : Prop :=
  ∀ p ∈ S, ∀ x, (ZMod.cast (Q x) : ZMod p) = P p (red p x)

theorem Joint.eq_iff {d : ℕ} [NeZero d] {S : Finset ℕ} {P : ∀ p : ℕ, Vec p → ZMod p}
    {Q : Vec d → ZMod d} (hQ : Joint S P Q) (hd : d = ∏ p ∈ S, p)
    (hs : ∀ p ∈ S, Nat.Prime p) (x y : Vec d) :
    Q x = Q y ↔ ∀ p ∈ S, P p (red p x) = P p (red p y) := by
  constructor
  · intro h p hp
    rw [← hQ p hp, ← hQ p hp, h]
  · intro h
    exact prime_ext S hd hs fun p hp ↦ by rw [hQ p hp, hQ p hp, h p hp]

theorem joint_domination {d : ℕ} [NeZero d] (S : Finset ℕ) (hd : d = ∏ p ∈ S, p)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ 2 + Word.threshold 81 < p)
    (P : ∀ p : ℕ, Vec p → ZMod p) (hP : ∀ p ∈ S, IsQuadratic (P p)) :
    ∃ Q : Vec d → ZMod d, Joint S P Q ∧
      Dominated ((star (graph Q) * graph Q)^81) (modulation Q) (Word.cost 81 ^ S.card) := by
  induction S using Finset.induction_on generalizing d with
  | empty =>
    rw [prod_empty] at hd
    subst d
    refine ⟨0, by simp [Joint], ?_⟩
    rw [card_empty, pow_zero]
    exact dominated_one _ _
  | @insert p S hp ih =>
    have hp' := hS p (mem_insert_self _ _)
    have hs (r : ℕ) (hr : r ∈ S) := hS r (mem_insert_of_mem hr)
    have h := prime_coprime_prod hp'.1 hp (fun r hr ↦ (hs r hr).1)
    rw [prod_insert hp] at hd
    subst d
    let : Fact p.Prime := ⟨hp'.1⟩
    let : NeZero (∏ r ∈ S, r) := ⟨right_ne_zero_of_mul (NeZero.ne (p * ∏ r ∈ S, r))⟩
    obtain ⟨Q,hQ,hdom⟩ := ih rfl hs (fun r hr ↦ hP r (mem_insert_of_mem hr))
    refine ⟨join h (P p) Q, ?_, ?_⟩
    · intro r hr x
      rcases mem_insert.mp hr with rfl | hr
      · exact cast_join_left h _ _ _
      · have hr' : r ∣ ∏ s ∈ S, s := dvd_prod_of_mem _ hr
        rw [← cast_twice hr' (dvd_mul_left _ p), cast_join_right h, hQ r hr,
          red_twice hr' (dvd_mul_left _ p)]
    · rw [card_insert_of_notMem hp, pow_succ' (Word.cost 81)]
      have hp2 : 2 < p := lt_of_le_of_lt (Nat.le_add_right _ _) hp'.2
      have hpL : Word.threshold 81 < p := lt_of_le_of_lt (Nat.le_add_left _ _) hp'.2
      exact dominate_join h (P p) Q 81 (C := Word.cost 81) (D := Word.cost 81 ^ S.card)
        (zero_le_one.trans (Word.one_le_cost 81))
        (graph_domination hp2 hpL (hP p (mem_insert_self _ _))) hdom

end Odd4.Finite
