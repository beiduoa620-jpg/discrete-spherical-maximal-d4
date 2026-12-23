module

public import Odd4.RationalMaps.Blocks

/-!
# Counting every image point, including singular values

Every scalar function g on the image is encoded by one table of p^r
derivative values per block. Equality of the tables implies equality of
the cleared polynomials, hence equality of g at the image of every point
of the common domain.
-/

@[expose] public section

noncomputable section

namespace Odd4.RationalMaps

open Finset MvPolynomial

variable {m n p r D L K : ℕ} [Fact p.Prime] {A B : Family m n p}

def outputs (A B : Family m n p) : Finset (Space n p) := (domain B).image (value A B)

def imagePiece (A B : Family m n p) (h : p-1 < K*(L+1))
    (g : outputs A B → ZMod p) (u : Exponents n K) : Poly m p :=
  piece A B L (interpolation g) (univ.filter fun e ↦ block h e = u)

def imageCode (A B : Family m n p) (h : p-1 < K*(L+1))
    (b : Fin r → Fin m) (x₀ : Space m p) (g : outputs A B → ZMod p)
    (z : Exponents n K × Exponents r p) : ZMod p :=
  jet p b x₀ (imagePiece A B h g z.1) z.2

theorem imageCode_injective (hA : ∀ i, (A i).totalDegree ≤ D)
    (hB : ∀ i, (B i).totalDegree ≤ D) (hr : rank A B = r)
    {a : Fin r → Fin n} {b : Fin r → Fin m} {x₀ : Space m p}
    (hx₀ : x₀ ∈ domain B) (hΔ : eval x₀ (minor A B a b) ≠ 0)
    (hL : n * D * L < p) (h : p-1 < K*(L+1)) :
    Function.Injective (imageCode A B h b x₀) := by
  intro g g' he
  have hpiece (u : Exponents n K) : imagePiece A B h g u = imagePiece A B h g' u := by
    unfold imagePiece
    refine selected_jet_injective hΔ (eval_common hx₀ L)
      ((degree_piece hA hB _ _ _).trans_lt hL) ((degree_piece hA hB _ _ _).trans_lt hL)
      (fun j ↦ preserves_piece hr a b j _ _ _) (fun j ↦ preserves_piece hr a b j _ _ _) ?_
    exact funext fun v ↦ congrFun he (u,v)
  funext y
  obtain ⟨x,hx,hxy⟩ := mem_image.mp y.property
  have recov (f : outputs A B → ZMod p) :
      (∑ u, blockFactor L u (value A B x) * eval x (imagePiece A B h f u)) =
        eval x (common B L) * f y := by
    unfold imagePiece
    rw [reconstruct A hx h (interpolation f), hxy, interpolate f y]
  apply mul_left_cancel₀ (eval_common hx L)
  rw [← recov g, ← recov g']
  exact Fintype.sum_congr _ _ fun u ↦ by rw [hpiece]

/-- Equation (10.1). The constant is (nD)^n. -/
theorem image_bound (hn : 0 < n) (hD : 0 < D)
    (hA : ∀ i, (A i).totalDegree ≤ D) (hB : ∀ i, (B i).totalDegree ≤ D)
    (hb : ∀ i, B i ≠ 0) (hp : m * (D+D) + n * D < p) :
    ((domain B).image (value A B)).card ≤ (n * D)^n * p^rank A B := by
  obtain ⟨a,b,hminor⟩ := hasMinor_rank A B
  obtain ⟨x₀,hx₀,hΔ⟩ := regular_point hA hB hb hp hminor
  let L := (p-1) / (n*D)
  have hL : n*D*L < p :=
    lt_of_le_of_lt (Nat.mul_div_le _ _) (Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos)
  have h : p-1 < n*D*(L+1) := Nat.lt_mul_div_succ _ (Nat.mul_pos hn hD)
  have hi := imageCode_injective hA hB rfl hx₀ hΔ hL h
  have hc := code_card _ hi
  rw [Fintype.card_coe (outputs A B)] at hc
  simpa only [Fintype.card_prod, Exponents, Fintype.card_fun, Fintype.card_fin,
    outputs] using hc

end Odd4.RationalMaps
