module

public import Odd4.Recovery.Anchors
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic.FieldSimp

/-!
# From a single quadratic to a finite covering family

Suppose each nonempty remainder of size `s` admits a quadratic covering
at least `(s-D)/M` of its points. Whenever `s > D+t`, each choice removes
at least `t/M` points. Thus `M` choices take a remainder of size at most
`D+2t` down to size at most `D+t`. The argument below uses only integer
cardinality inequalities.
-/

@[expose] public section

namespace Odd4.Cover

open Finset Odd4.Recovery Polynomial

/-- Abscissas at which the prescribed ordinate is given by `p`. -/
def matched (S : Finset ℤ) (f : ℤ → ℤ) (p : ℚ[X]) : Finset ℤ :=
  S.filter fun x => p.eval (x : ℚ) = (f x : ℚ)

/-- Abscissas missed by every polynomial in the finite family. -/
def missed (S : Finset ℤ) (f : ℤ → ℤ) (P : Finset ℚ[X]) : Finset ℤ :=
  S.filter fun x => ∀ p ∈ P, p.eval (x : ℚ) ≠ (f x : ℚ)

/-- The one-polynomial estimate, uniform over all nonempty subsets of `S`. -/
def Extraction (S : Finset ℤ) (f : ℤ → ℤ) (M D : ℕ) : Prop :=
  ∀ T : Finset ℤ, T ⊆ S → T.Nonempty → ∃ p : ℚ[X], p.natDegree ≤ 2 ∧
    T.card ≤ M * (matched T f p).card + D

variable {S T : Finset ℤ} {f : ℤ → ℤ} {M D : ℕ}

lemma polynomial_of_quadratic (h : QuadraticOn T f) :
    ∃ p : ℚ[X], p.natDegree ≤ 2 ∧ ∀ x ∈ T, p.eval (x : ℚ) = (f x : ℚ) := by
  obtain ⟨d,a,b,c,hd,he⟩ := h
  let p : ℚ[X] := C ((a : ℚ)/d) * X^2 + C ((b : ℚ)/d) * X^1 + C ((c : ℚ)/d) * X^0
  refine ⟨p,?_,?_⟩
  · apply natDegree_add_le_of_degree_le
    · exact natDegree_add_le_of_degree_le (natDegree_C_mul_X_pow_le _ _)
        ((natDegree_C_mul_X_pow_le _ 1).trans (by decide))
    · exact (natDegree_C_mul_X_pow_le _ 0).trans (by decide)
  · intro x hx
    have he' : (d : ℚ) * f x = a * (x : ℚ)^2 + (b : ℚ)*x + c := by exact_mod_cast he x hx
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    simp only [p,eval_add,eval_mul,eval_C,eval_pow,eval_X,pow_one,pow_zero,mul_one]
    field_simp
    linear_combination -he'

@[simp] lemma missed_empty (S : Finset ℤ) (f : ℤ → ℤ) : missed S f ∅ = S := by
  simp [missed]

lemma missed_subset (S : Finset ℤ) (f : ℤ → ℤ) (P : Finset ℚ[X]) : missed S f P ⊆ S :=
  filter_subset _ _

private lemma missed_insert (P : Finset ℚ[X]) (p : ℚ[X]) :
    (missed S f (insert p P)).card + (matched (missed S f P) f p).card =
      (missed S f P).card := by
  have he : missed S f (insert p P) =
      (missed S f P).filter (fun x : ℤ => ¬ p.eval (x : ℚ) = (f x : ℚ)) := by
    ext x
    simp [missed,and_left_comm,and_comm]
  rw [he,add_comm]
  exact card_filter_add_card_filter_not _

private lemma missed_union (P Q : Finset ℚ[X]) :
    missed S f (P ∪ Q) = missed (missed S f P) f Q := by
  ext x
  simp only [missed,mem_filter,forall_mem_union,and_assoc]

namespace Extraction

lemma mono (h : Extraction S f M D) (hs : T ⊆ S) : Extraction T f M D :=
  fun U hu hn => h U (hu.trans hs) hn

private lemma steps (h : Extraction S f M D) (t r : ℕ) :
    ∃ P : Finset ℚ[X], P.card ≤ r ∧ (∀ p ∈ P, p.natDegree ≤ 2) ∧
      ((missed S f P).card ≤ D+t ∨ M * (missed S f P).card + r*t ≤ M*S.card) := by
  induction r with
  | zero => exact ⟨∅,by simp⟩
  | succ r ih =>
    obtain ⟨P,hc,hdeg,hp⟩ := ih
    by_cases hs : (missed S f P).card ≤ D+t
    · exact ⟨P,hc.trans (Nat.le_succ _),hdeg,Or.inl hs⟩
    have hpos := card_pos.mp (show 0 < (missed S f P).card by omega)
    obtain ⟨p,hpd,he⟩ := h _ (missed_subset S f P) hpos
    have hgain : t ≤ M * (matched (missed S f P) f p).card := by omega
    refine ⟨insert p P,(card_insert_le p P).trans (Nat.succ_le_succ hc),?_,Or.inr ?_⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact hpd
      · exact hdeg q hq
    · calc
        _ ≤ M * ((missed S f (insert p P)).card + (matched (missed S f P) f p).card) +
              r*t := by rw [mul_add,Nat.succ_mul]; omega
        _ = M * (missed S f P).card + r*t := by rw [missed_insert]
        _ ≤ _ := hp.resolve_left hs

private lemma halve (h : Extraction S f M D) (hm : 0 < M) {t : ℕ}
    (hs : S.card ≤ D + 2*t) :
    ∃ P : Finset ℚ[X], P.card ≤ M ∧ (∀ p ∈ P, p.natDegree ≤ 2) ∧
      (missed S f P).card ≤ D+t := by
  obtain ⟨P,hc,hdeg,hp⟩ := h.steps t M
  refine ⟨P,hc,hdeg,?_⟩
  rcases hp with hp | hp
  · exact hp
  · rw [← mul_add] at hp
    have := Nat.le_of_mul_le_mul_left hp hm
    omega

/-- All but `D+1` points can be covered by at most `k*M` quadratics
when the original set has at most `D+2^k` elements. -/
theorem cover (h : Extraction S f M D) (hm : 0 < M) {k : ℕ}
    (hs : S.card ≤ D + 2^k) :
    ∃ P : Finset ℚ[X], P.card ≤ k*M ∧ (∀ p ∈ P, p.natDegree ≤ 2) ∧
      (missed S f P).card ≤ D+1 := by
  induction k generalizing S with
  | zero => exact ⟨∅,by simpa using hs⟩
  | succ k ih =>
    rw [pow_succ'] at hs
    obtain ⟨P,hc,hdeg,hr⟩ := h.halve hm hs
    obtain ⟨Q,hc',hdeg',he⟩ := ih (h.mono (missed_subset S f P)) hr
    refine ⟨P ∪ Q,?_,?_,by rw [missed_union]; exact he⟩
    · rw [Nat.succ_mul,add_comm]
      exact (card_union_le _ _).trans (Nat.add_le_add hc hc')
    · intro p hp
      exact (mem_union.mp hp).elim (hdeg p) (hdeg' p)

end Extraction
end Odd4.Cover
