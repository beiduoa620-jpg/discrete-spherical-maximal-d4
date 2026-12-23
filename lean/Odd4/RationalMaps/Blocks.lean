module

public import Odd4.RationalMaps.Interpolation
public import Odd4.RationalMaps.Restriction

/-!
# Blocks of exponents and clearing denominators

For αᵢ = (L+1)bᵢ + sᵢ with 0≤sᵢ≤L, remove the factor depending on b.
The remaining monomial is multiplied by H=∏ᵢ Bᵢ^L, so its i-th factor
becomes Aᵢ^sᵢ Bᵢ^(L−sᵢ). All such numerators obey the same differential
equations and have total degree at most nDL.
-/

@[expose] public section

noncomputable section

namespace Odd4.RationalMaps

open Finset MvPolynomial

variable {m n p r D L K : ℕ} [Fact p.Prime]

def small (L : ℕ) (e : Exponents n p) (i : Fin n) := (e i).val % (L+1)

omit [Fact p.Prime] in
theorem small_le (L : ℕ) (e : Exponents n p) (i : Fin n) : small L e i ≤ L :=
  Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos L))

def block (h : p-1 < K * (L+1)) (e : Exponents n p) : Exponents n K :=
  fun i ↦ ⟨(e i).val / (L+1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
    (lt_of_le_of_lt (Nat.le_pred_of_lt (e i).isLt) h)⟩

def blockFactor (L : ℕ) (b : Exponents n K) (y : Space n p) : ZMod p :=
  ∏ i, y i ^ ((L+1) * (b i).val)

theorem split_power (h : p-1 < K * (L+1)) (e : Exponents n p) (y : Space n p) :
    blockFactor L (block h e) y * (∏ i, y i ^ small L e i) = powerValue e y := by
  unfold blockFactor powerValue
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ by rw [← pow_add, show (L+1) * ((block h e) i).val +
    small L e i = (e i).val from Nat.div_add_mod _ _]

def common (B : Family m n p) (L : ℕ) : Poly m p := ∏ i, (B i)^L

def term (A B : Family m n p) (L : ℕ) (e : Exponents n p) : Poly m p :=
  ∏ i, (A i)^(small L e i) * (B i)^(L - small L e i)

def piece (A B : Family m n p) (L : ℕ) (c : Exponents n p → ZMod p)
    (S : Finset (Exponents n p)) : Poly m p :=
  ∑ e ∈ S, C (c e) * term A B L e

variable {A B : Family m n p}

theorem eval_common {x : Space m p} (hx : x ∈ domain B) (L : ℕ) :
    eval x (common B L) ≠ 0 := by
  rw [common, map_prod]
  exact prod_ne_zero_iff.mpr fun i _ ↦ by rw [map_pow]; exact pow_ne_zero _ (mem_domain.mp hx i)

theorem eval_term (A : Family m n p) {x : Space m p} (hx : x ∈ domain B)
    (L : ℕ) (e : Exponents n p) :
    eval x (term A B L e) =
      eval x (common B L) * ∏ i, (value A B x i)^(small L e i) := by
  rw [term, common, map_prod, map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, map_pow, map_pow, ← value_mul (A := A) hx i, mul_pow,
    mul_assoc, ← pow_add, Nat.add_sub_of_le (small_le L e i), mul_comm]

omit [Fact p.Prime] in
theorem degree_term (hA : ∀ i, (A i).totalDegree ≤ D)
    (hB : ∀ i, (B i).totalDegree ≤ D) (L : ℕ) (e : Exponents n p) :
    (term A B L e).totalDegree ≤ n*D*L := by
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans (b := ∑ _i : Fin n, L * D) ?_ ?_
  · refine sum_le_sum fun i _ ↦ (totalDegree_mul _ _).trans ?_
    refine (Nat.add_le_add ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hA i)))
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hB i)))).trans_eq ?_
    rw [← Nat.add_mul, Nat.add_sub_of_le (small_le L e i)]
  · rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    exact le_of_eq (by ring)

theorem degree_piece (hA : ∀ i, (A i).totalDegree ≤ D)
    (hB : ∀ i, (B i).totalDegree ≤ D) (L : ℕ) (c : Exponents n p → ZMod p)
    (S : Finset (Exponents n p)) : (piece A B L c S).totalDegree ≤ n*D*L := by
  refine totalDegree_finsetSum_le fun e _ ↦ (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact degree_term hA hB _ _

theorem preserves_term (hr : rank A B = r) (a : Fin r → Fin n) (b : Fin r → Fin m)
    (j : Fin m) (L : ℕ) (e : Exponents n p) :
    (tangent A B a b j).Preserves (term A B L e) (common B L) := by
  refine Direction.Preserves.prod univ fun i _ ↦ ?_
  have hh : (tangent A B a b j).Preserves (B i) (B i) := rfl
  have h := ((tangent_preserves hr a b j i).pow (small L e i)).mul (hh.pow (L - small L e i))
  rwa [← pow_add, Nat.add_sub_of_le (small_le L e i)] at h

theorem preserves_piece (hr : rank A B = r) (a : Fin r → Fin n) (b : Fin r → Fin m)
    (j : Fin m) (L : ℕ) (c : Exponents n p → ZMod p) (S : Finset (Exponents n p)) :
    (tangent A B a b j).Preserves (piece A B L c S) (common B L) :=
  Direction.Preserves.sum _ fun e _ ↦ (preserves_term hr a b j L e).scale _

/-- Reassemble the pullback at any parameter point in the domain. -/
theorem reconstruct (A : Family m n p) {x : Space m p} (hx : x ∈ domain B)
    (h : p-1 < K * (L+1)) (c : Exponents n p → ZMod p) :
    (∑ b : Exponents n K, blockFactor L b (value A B x) *
      eval x (piece A B L c (univ.filter fun e ↦ block h e = b))) =
    eval x (common B L) * ∑ e, c e * powerValue e (value A B x) := by
  rw [← sum_fiberwise univ (block h) (fun e ↦ c e * powerValue e (value A B x)), mul_sum]
  refine Fintype.sum_congr _ _ fun b ↦ ?_
  rw [piece, map_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun e he ↦ ?_
  rw [map_mul, eval_C, eval_term _ hx, ← (mem_filter.mp he).2,
    ← split_power h e (value A B x)]
  ring

end Odd4.RationalMaps
