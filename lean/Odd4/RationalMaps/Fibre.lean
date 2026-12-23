module

public import Odd4.RationalMaps.Separation
public import Odd4.RationalMaps.Image

/-!
# A uniform bound for all regular fibres

A family of separating polynomials of degree ≤ d < p has size at most
(d+1)^m by recording all derivatives of its linear combinations at zero.
Each fibre has p^(m-r) slices and the same bound applies on every slice.
-/

@[expose] public section

noncomputable section

namespace Odd4.RationalMaps

open Finset MvPolynomial

variable {m n p r D d : ℕ} [Fact p.Prime] {A B : Family m n p}
  {a : Fin r → Fin n} {b : Fin r → Fin m}

/-- Evaluating at the points recovers the coefficients of the combination
up to nonzero scalar factors. -/
theorem separator_card {T : Finset (Space m p)} (hd : d < p)
    (hs : ∀ x ∈ T, ∃ P : Poly m p, P.totalDegree ≤ d ∧ eval x P ≠ 0 ∧
      ∀ y ∈ T, y ≠ x → eval y P = 0) :
    T.card ≤ (d+1)^m := by
  choose F hF hxF hvan using fun x : T ↦ hs x x.property
  let P (g : T → ZMod p) : Poly m p := ∑ x : T, C (g x) * F x
  have hdeg (g) : (P g).totalDegree < d+1 := by
    apply Nat.lt_succ_of_le
    apply totalDegree_finsetSum_le
    intro x _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact hF _
  have he (g) (x : T) : eval x.val (P g) = g x * eval x.val (F x) := by
    unfold P
    rw [map_sum, sum_eq_single x]
    · rw [map_mul, eval_C]
    · intro y _ hy
      rw [map_mul, hvan y x x.property (fun e ↦ hy (Subtype.ext e.symm)), mul_zero]
    · simp
  let code (g : T → ZMod p) := jet (d+1) id (0 : Space m p) (P g)
  have hinj : Function.Injective code := by
    intro g g' h
    have hpoly := jet_injective (d := d+1) (x := (0 : Space m p)) hd (hdeg g) (hdeg g') h
    funext x
    apply mul_right_cancel₀ (hxF x)
    rw [← he g x, ← he g' x, hpoly]
  have hh := code_card _ hinj
  rw [Fintype.card_coe T, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hh
  exact hh

def regular (B : Family m n p) (Δ : Poly m p) : Finset (Space m p) :=
  (domain B).filter fun x ↦ eval x Δ ≠ 0

theorem regular_subset (B : Family m n p) (Δ : Poly m p) : regular B Δ ⊆ domain B :=
  filter_subset _ _

theorem exception_bound (hm : 0 < m) (hA : ∀ i, (A i).totalDegree ≤ D)
    (hB : ∀ i, (B i).totalDegree ≤ D) (hΔ : minor A B a b ≠ 0) :
    (domain B \ regular B (minor A B a b)).card ≤ r * (D+D) * p^(m-1) := by
  refine le_trans (card_le_card ?_) ((zeros hm hΔ).trans
    (Nat.mul_le_mul_right _ (degree_minor hA hB a b)))
  intro x hx
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  exact mem_filter.mpr ⟨mem_univ _, by_contra fun h ↦ hn (mem_filter.mpr ⟨hx,h⟩)⟩

theorem slice_bound (hA : ∀ i, (A i).totalDegree ≤ D) (hB : ∀ i, (B i).totalDegree ≤ D)
    (hp : r * D < p) (a : Fin r → Fin n) (b : Fin r → Fin m)
    (y : Space n p) (z : remaining b → ZMod p) :
    (((regular B (minor A B a b)).filter fun x ↦ value A B x = y).filter
      fun x ↦ freeze b x = z).card ≤ (r * D + 1)^m := by
  refine separator_card hp fun x hx ↦ ?_
  obtain ⟨hx,hz⟩ := mem_filter.mp hx
  obtain ⟨hx,hy⟩ := mem_filter.mp hx
  obtain ⟨hx,hΔ⟩ := mem_filter.mp hx
  obtain ⟨P,hP,hxP,hvan⟩ := separates hA hB hx hΔ
  refine ⟨P,hP,hxP,fun x' hx' ↦ ?_⟩
  obtain ⟨hx',hz'⟩ := mem_filter.mp hx'
  obtain ⟨hx',hy'⟩ := mem_filter.mp hx'
  exact hvan x' ((mem_filter.mp hx').1) (hy'.trans hy.symm) (hz'.trans hz.symm)

theorem fibre_bound (hA : ∀ i, (A i).totalDegree ≤ D) (hB : ∀ i, (B i).totalDegree ≤ D)
    (hp : r * D < p) (hΔ : minor A B a b ≠ 0) (y : Space n p) :
    ((regular B (minor A B a b)).filter fun x ↦ value A B x = y).card ≤
      (r * D + 1)^m * p^(m-r) := by
  let T := (regular B (minor A B a b)).filter fun x ↦ value A B x = y
  have hsum := sum_le_sum (s := univ) (fun z _ ↦ slice_bound hA hB hp a b y z)
  have he : (∑ z, (T.filter fun x ↦ freeze b x = z).card) = T.card := by
    simpa only [sum_const, smul_eq_mul, mul_one] using
      sum_fiberwise T (freeze b) (fun _ : Space m p ↦ (1 : ℕ))
  have rem : (remaining b).card = m-r := by
    rw [remaining, card_compl, card_image_of_injective _ (minor_columns hΔ),
      card_univ, Fintype.card_fin, Fintype.card_fin]
  rw [he, sum_const, card_univ, smul_eq_mul, Fintype.card_fun, ZMod.card,
    Fintype.card_coe (remaining b), rem, mul_comm] at hsum
  exact hsum

end Odd4.RationalMaps
