module

public import Odd4.Finite.LevelEnergy
public import Odd4.Finite.Slices

/-!
# Polynomial selectors on finite groups

The full product d of the chosen primes suffices in the mass condition.
The factor 16 in squared energy arises from the complete operator on the
cofactor L only. Neither the selector nor the input has to split as a tensor
over the prime factors.
-/

@[expose] public section

noncomputable section

namespace Odd4.Finite

open Finset
open scoped Matrix

/-- The one-prime form of (11.2), raised to the 162nd power. -/
theorem V_polynomial_prime {p : ℕ} [Fact p.Prime] (hp : 2 < p) (hl : Word.threshold 81 < p)
    {P : Vec p → ZMod p} (hP : IsQuadratic P) (F : Vec p → ℂ)
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ s, (∑ y with P y = s, ‖F y‖ ^ 2) ≤ M ^ 2) :
    (∑ x, ‖V F x (P x)‖ ^ 2) ^ 81 ≤ Word.cost 81 *
      ((∑ y, ‖F y‖ ^ 2) ^ 80 * Real.sqrt (∑ y, ‖F y‖ ^ 2) * M) := by
  have h : Dominated ((star (graph P) * graph P)^81) (levelMod P) (Word.cost 81) :=
    graph_domination hp hl hP
  simp only [← graph_mulVec P]
  exact h.energy (k := 80) (zero_le_one.trans (Word.one_le_cost 81)) F hM hf

section Product

variable {d L : ℕ} [NeZero d] [NeZero L]

theorem tensor_graph_apply (h : d.Coprime L) (Q : Vec d → ZMod d) (F : Vec (d * L) → ℂ)
    (u : Vec d) (v : Vec L) :
    (tensor (crtVec h) (graph Q) 1 *ᵥ F) ((crtVec h).symm (u,v)) = graphV h Q F u v := by
  change (tensor (crtVec h) (graph Q) 1 *ᵥ F) ((crtVec h).symm (u,v)) =
    V (fun z ↦ splitInput h F z v) u (Q u)
  rw [← graph_mulVec]
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (crtVec h).symm, Fintype.sum_prod_type]
  simp only [tensor_apply, Equiv.apply_symm_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, splitInput]

theorem tensor_graph_energy (h : d.Coprime L) (Q : Vec d → ZMod d) (F : Vec (d * L) → ℂ) :
    (∑ x, ‖(tensor (crtVec h) (graph Q) 1 *ᵥ F) x‖ ^ 2) =
      ∑ u, ∑ v, ‖graphV h Q F u v‖ ^ 2 := by
  rw [← Equiv.sum_comp (crtVec h).symm, Fintype.sum_prod_type]
  simp only [tensor_graph_apply]

variable {S : Finset ℕ} {P : ∀ p : ℕ, Vec p → ZMod p} {Q : Vec d → ZMod d}

theorem Joint.selector (hQ : Joint S P Q) (hd : d = ∏ p ∈ S, p)
    (hs : ∀ p ∈ S, Nat.Prime p) {x : Vec (d * L)} {r : ZMod (d * L)}
    (hr : ∀ p ∈ S, (ZMod.cast r : ZMod p) = P p (red p x)) :
    (ZMod.cast r : ZMod d) = Q (red d x) := by
  refine prime_ext S hd hs fun p hp ↦ ?_
  have hp' : p ∣ d := hd ▸ dvd_prod_of_mem _ hp
  rw [cast_twice hp' (dvd_mul_right _ L), hQ p hp, red_twice hp' (dvd_mul_right _ L)]
  exact hr p hp

theorem Joint.mass (hQ : Joint S P Q) (h : d.Coprime L) (hd : d = ∏ p ∈ S, p)
    (hs : ∀ p ∈ S, Nat.Prime p) (F : Vec (d * L) → ℂ) {M : ℝ}
    (hmass : ∀ x₀ : Vec (d * L),
      (∑ y with ∀ p ∈ S, P p (red p y) = P p (red p x₀), ‖F y‖ ^ 2) ≤ M ^ 2)
    (s : ZMod d) :
    (∑ y with Q (crtVec h y).1 = s, ‖F y‖ ^ 2) ≤ M ^ 2 := by
  by_cases hne : ∃ u, Q u = s
  · obtain ⟨u,rfl⟩ := hne
    let x₀ := (crtVec h).symm (u, (0 : Vec L))
    refine le_trans (le_of_eq ?_) (hmass x₀)
    refine sum_congr (filter_congr fun y _ ↦ ?_) (fun _ _ ↦ rfl)
    have he : Q u = Q (red d x₀) := by simp only [x₀, red_crtVec_left]
    rw [he, crtVec_apply, hQ.eq_iff hd hs]
    refine forall_congr' fun p ↦ forall_congr' fun hp ↦ ?_
    have hp' : p ∣ d := hd ▸ dvd_prod_of_mem _ hp
    rw [red_twice hp' (dvd_mul_right _ L), red_twice hp' (dvd_mul_right _ L)]
  · have h₀ : (univ.filter fun y ↦ Q (crtVec h y).1 = s) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ hy ↦ hne ⟨_, (mem_filter.mp hy).2⟩
    rw [h₀, sum_empty]
    exact sq_nonneg _

end Product

/-- The explicit finite-group estimate underlying (12.8). -/
theorem V_polynomial : PolynomialStatement := by
  refine ⟨2 + Word.threshold 81, Word.cost 81, Word.one_le_cost 81, ?_⟩
  intro q d L hq S E r P hd he hS hP hr F M hM hf
  subst q
  let : NeZero d := ⟨left_ne_zero_of_mul (NeZero.ne (d * L))⟩
  let : NeZero L := ⟨right_ne_zero_of_mul (NeZero.ne (d * L))⟩
  have h : d.Coprime L := by
    rw [hd]
    exact Nat.coprime_prod_left_iff.mpr fun p hp ↦ (hS p hp).2.2
  have hp (p : ℕ) (hp : p ∈ S) := (hS p hp).1
  obtain ⟨Q, hQ, hdom⟩ := joint_domination S hd (fun p h ↦ ⟨hp p h, (hS p h).2.1⟩) P hP
  have hsel (x) (hx : x ∈ E) : (ZMod.cast (r x) : ZMod d) = Q (red d x) :=
    hQ.selector hd hp (fun p h ↦ hr p h x hx)
  have hgraph := V_graph_crt h E r Q hsel F
  have hpow := hdom.graph_energy (crtVec h)
    (pow_nonneg (zero_le_one.trans (Word.one_le_cost 81)) _) F hM (hQ.mass h hd hp F hf)
  rw [tensor_graph_energy] at hpow
  refine (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ sq_nonneg _) hgraph 81).trans ?_
  rw [mul_pow, mul_assoc (16 ^ 81 : ℝ)]
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

end Odd4.Finite
