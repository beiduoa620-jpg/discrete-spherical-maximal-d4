module

public import Odd4.Finite.Grid

/-!
# Relations over a selected coordinate list

For each remaining coordinate record a polynomial relation and one nonzero
coefficient polynomial. Where the chosen coefficients are nonvanishing,
each coordinate has at most D possible values. A union bound controls the
exceptional parameters on a grid or on a single modulation orbit.
-/

@[expose] public section

noncomputable section

namespace Odd4.Finite.Box

open Finset Polynomial
open scoped Classical

variable {I J Z A X₀ : Type} {K : Type} [Field K] {D L : ℕ}

/-- One polynomial relation for every coordinate in Z over the coordinates in I. -/
structure Relations (I Z K : Type) [Field K] (D : ℕ) where
  coeff : Z → Powers (Option I) D → K
  index : Z → Fin (D+1)
  nonzero : ∀ z, part (coeff z) (index z) ≠ 0

namespace Relations

variable [Fintype I] [DecidableEq I] (R : Relations I Z K D)

def Holds (x : I → K) (y : Z → K) : Prop :=
  ∀ z, value (R.coeff z) (extend x (y z)) = 0

def Visible (x : I → K) : Prop :=
  ∀ z, value (part (R.coeff z) (R.index z)) x ≠ 0

theorem of_maximal (f : X₀ → I → K) (g : X₀ → Z → K)
    (h : ∀ z, ¬ Independent D (fun x ↦ extend (f x) (g x z))) :
    ∃ R : Relations I Z K D, ∀ x, R.Holds (f x) (g x) := by
  choose c hc he using (fun z ↦ dependent_witness (h z))
  choose j hj using (fun z ↦ exists_part_ne (hc z))
  exact ⟨⟨c,j,hj⟩, fun x z ↦ he z x⟩

variable [Fintype Z]

theorem card_fibre (S : Finset X₀) (g : X₀ → Z → K) (hg : Function.Injective g)
    (x : I → K) (h : ∀ a ∈ S, R.Visible x ∧ R.Holds x (g a)) :
    S.card ≤ D ^ Fintype.card Z := by
  by_cases hs : S.Nonempty
  · obtain ⟨a, ha⟩ := hs
    let roots (z : Z) := (specialize (R.coeff z) x).roots.toFinset
    have hr (z : Z) : (roots z).card ≤ D :=
      (Multiset.toFinset_card_le _).trans
        ((card_roots' _).trans (degree_specialize (R.coeff z) x))
    have hm (b : S) (z : Z) : g b z ∈ roots z := by
      have hne := specialize_ne_zero (R.coeff z) x ((h a ha).1 z)
      apply Multiset.mem_toFinset.mpr
      apply (mem_roots hne).mpr
      rw [Polynomial.IsRoot.def, eval_specialize]
      exact (h b b.property).2 z
    let j (b : S) : ∀ z, roots z := fun z ↦ ⟨g b z, hm b z⟩
    have hj : Function.Injective j := by
      intro b b' he
      apply Subtype.ext
      apply hg
      funext z
      exact congrArg Subtype.val (congrFun he z)
    have hc := Fintype.card_le_of_injective j hj
    rw [Fintype.card_coe, Fintype.card_pi] at hc
    refine hc.trans ?_
    simpa only [Fintype.card_coe, prod_const, card_univ] using
      (prod_le_prod (s := (univ : Finset Z)) (fun z _ ↦ hr z))
  · rw [not_nonempty_iff_eq_empty.mp hs, card_empty]
    exact Nat.zero_le _

theorem card_image [Fintype K] (S : Finset X₀) (f : X₀ → I → K) (g : X₀ → Z → K)
    (hg : Function.Injective g) (h : ∀ a ∈ S, R.Visible (f a) ∧ R.Holds (f a) (g a)) :
    S.card ≤ Fintype.card K ^ Fintype.card I * D ^ Fintype.card Z := by
  have hc (v : I → K) : (S.filter fun a ↦ f a = v).card ≤ D ^ Fintype.card Z := by
    refine R.card_fibre _ g hg v fun a ha ↦ ?_
    rw [← (mem_filter.mp ha).2]
    exact h a (mem_filter.mp ha).1
  have hs := sum_le_sum (s := univ) fun v _ ↦ hc v
  rw [sum_const, card_univ, smul_eq_mul, Fintype.card_fun] at hs
  refine le_trans (le_of_eq ?_) hs
  simpa only [sum_const, smul_eq_mul, mul_one] using
    (sum_fiberwise S f (fun _ ↦ 1 : X₀ → ℕ)).symm

/-- Union bound in a form that avoids division by the parameter cardinality. -/
theorem count_hidden [Fintype X₀] [DecidableEq K] (f : X₀ → I → K) (m B : ℕ)
    (h : ∀ z, (univ.filter fun a ↦ value (part (R.coeff z) (R.index z)) (f a) = 0).card *
      m ≤ B) :
    (univ.filter fun a ↦ ¬ R.Visible (f a)).card * m ≤ Fintype.card Z * B := by
  let bad (z : Z) := univ.filter fun a ↦ value (part (R.coeff z) (R.index z)) (f a) = 0
  have hsub : (univ.filter fun a ↦ ¬ R.Visible (f a)) ⊆ univ.biUnion bad := by
    intro a ha
    have hn := (mem_filter.mp ha).2
    unfold Visible at hn
    push Not at hn
    obtain ⟨z, hz⟩ := hn
    exact mem_biUnion.mpr ⟨z, mem_univ _, mem_filter.mpr ⟨mem_univ _, hz⟩⟩
  refine (Nat.mul_le_mul_right m ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  simpa only [sum_const, card_univ, smul_eq_mul] using
    (sum_le_sum (s := univ) fun z _ ↦ h z)

theorem count_hidden_grid [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq K]
    {f : (J → A) → I → K} {ι : A → K} (hf : Independent D f)
    (hr : RationalGrid L ι f) (hι : Function.Injective ι) :
    (univ.filter fun a ↦ ¬ R.Visible (f a)).card * Fintype.card A ≤
      Fintype.card Z *
        (Fintype.card J * (Fintype.card I * (D * L)) * Fintype.card (J → A)) := by
  exact R.count_hidden f _ _ fun z ↦
    (hr.test hι _).count (hf.witness (R.nonzero z))

theorem count_hidden_line [Fintype A] [DecidableEq K]
    {f : A → I → K} {ι : A → K} (hr : RationalLine L ι f)
    (hι : Function.Injective ι) (h0 : ∃ a, R.Visible (f a)) :
    (univ.filter fun a ↦ ¬ R.Visible (f a)).card ≤
      Fintype.card Z * (Fintype.card I * (D * L)) := by
  obtain ⟨a, ha⟩ := h0
  rw [← Nat.mul_one (univ.filter _).card]
  apply R.count_hidden f
  intro z
  rw [Nat.mul_one]
  exact hr.zero_count hι _ ⟨a, ha z⟩

end Relations

end Odd4.Finite.Box
