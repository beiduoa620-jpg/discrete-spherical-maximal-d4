module

public import Odd4.Weighted.Valuation.Cosets
public import Odd4.Endpoint

/-!
# Estimates for one valuation

A squared radius 2^j a, with a odd, reduces to a when j=0 and to 2a
otherwise. The sphere bijection preserves the normalizing cardinality,
the sum, and the largest individual summand. Applying the endpoint bounds
on each coset therefore gives constants independent of j.
-/

@[expose] public section

noncomputable section

namespace Odd4.Weighted.Coset

open Finset

def reduced (j a : ℕ) := if j = 0 then a else 2 * a

theorem reduced_admissible (j : ℕ) {a : ℕ} (ha : Odd a) : Admissible (reduced j a) := by
  unfold reduced
  split
  · exact admissible_of_odd ha
  · obtain ⟨k,hk⟩ := ha
    rintro ⟨m,hm⟩
    omega

theorem sphere_map (j a : ℕ) :
    sphere (2^j * a) = (sphere (reduced j a)).map (UEmbedding (j-1)) := by
  cases j with
  | zero =>
    ext v
    simp [UEmbedding, reduced]
  | succ j => simpa only [reduced, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one] using
      sphere_two_pow_succ_mul j a

theorem sphere_size (j a : ℕ) : (sphere (2^j * a)).card = (sphere (reduced j a)).card := by
  rw [sphere_map, card_map]

theorem sphere_sum {G : Type} [AddCommMonoid G] (F : Point → G) (j a : ℕ) (b z : Point) :
    (∑ v ∈ sphere (2^j * a), F (shift (j-1) b z - v)) =
      ∑ v ∈ sphere (reduced j a), F (shift (j-1) b (z-v)) := by
  rw [sphere_map, sum_map]
  simp only [shift_sub]

theorem avg_shift (f : Point → ℂ) (j a : ℕ) (b z : Point) :
    avg (2^j * a) f (shift (j-1) b z) =
      avg (reduced j a) (fun y ↦ f (shift (j-1) b y)) z := by
  rw [avg, avg, sphere_sum, sphere_size]

theorem largest_shift (F : Point → ℝ) (j a : ℕ) (b z : Point) :
    largest (2^j * a) F (shift (j-1) b z) =
      largest (reduced j a) (fun y ↦ F (shift (j-1) b y)) z := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v,hv,he⟩ := largest_attained (2^j * a) F (shift (j-1) b z)
    rw [sphere_map, mem_map] at hv
    obtain ⟨u,hu,rfl⟩ := hv
    rw [he, shift_sub]
    exact le_largest _ (fun y ↦ F (shift (j-1) b y)) z u hu
  · obtain ⟨v,hv,he⟩ := largest_attained (reduced j a) (fun y ↦ F (shift (j-1) b y)) z
    have hm : UEmbedding (j-1) v ∈ sphere (2^j * a) := by
      rw [sphere_map]
      exact mem_map.mpr ⟨v,hv,rfl⟩
    rw [he, ← shift_sub]
    exact le_largest _ _ _ _ hm

theorem trim_shift (F : Point → ℝ) (j a : ℕ) (b z : Point) :
    trim (2^j * a) F (shift (j-1) b z) =
      trim (reduced j a) (fun y ↦ F (shift (j-1) b y)) z := by
  rw [trim, trim, sphere_sum, largest_shift, sphere_size]

variable {C t : ℝ} {f : Point → ℂ}

theorem selected_trim (hC : 0 ≤ C) (h : LinearizedTrim C) (j : ℕ)
    (hf : Summable (fun y ↦ ‖f y‖ ^ 2)) (E : Finset Point) (a : Point → ℕ)
    (ha : ∀ x ∈ E, Odd (a x)) :
    (∑ x ∈ E, trim (2^j * a x) (fun y ↦ ‖f y‖) x ^ 2) ≤ C * ∑' y, ‖f y‖ ^ 2 := by
  refine transfer (j-1) E hf hC _ ?_
  intro b S hS
  let g (z : Point) := ‖f (shift (j-1) b z)‖
  have hg : Summable (fun z ↦ g z ^ 2) := hf.comp_injective (shift_injective _ _)
  let n (z : Point) := reduced j (a (shift (j-1) b z))
  have hn (z : Point) (hz : z ∈ S) : Admissible (n z) :=
    reduced_admissible j (ha _ (hS z hz))
  have he := h g (fun _ ↦ norm_nonneg _) hg S n hn
  simp only [trim_shift]
  exact he

theorem selected_weak (hC : 0 ≤ C) (h : LinearizedTrim C) (j : ℕ)
    (hf : Summable (fun y ↦ ‖f y‖ ^ 2)) (ht : 0 < t)
    (E : Finset Point) (a : Point → ℕ) (ha : ∀ x ∈ E, Odd (a x))
    (he : ∀ x ∈ E, t < ‖avg (2^j * a x) f x‖) :
    (E.card : ℝ) * t ^ 2 ≤ (4*C + 81/16) * ∑' y, ‖f y‖ ^ 2 := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine transfer (j-1) E hf (by positivity) _ ?_
  intro b S hS
  let g (z : Point) := f (shift (j-1) b z)
  have hg : Summable (fun z ↦ ‖g z‖ ^ 2) := hf.comp_injective (shift_injective _ _)
  let n (z : Point) := reduced j (a (shift (j-1) b z))
  have hn (z : Point) (hz : z ∈ S) : Admissible (n z) :=
    reduced_admissible j (ha _ (hS z hz))
  rw [sum_const, nsmul_eq_mul]
  refine selected_weak_bound h sphere_lower hg ht S n hn fun z hz ↦ ?_
  have hh := he _ (hS z hz)
  rw [avg_shift] at hh
  exact hh

theorem weak22 (hC : 0 ≤ C) (h : LinearizedTrim C) (j : ℕ) :
    Weak22 (Val j) (4*C + 81/16) := by
  classical
  intro f hf t ht E
  apply finite_ncard_of_finset_bound
  intro S hS
  have hval : ∃ n, Val j n := ⟨2^j * 1,1,odd_one,rfl⟩
  have hw (x : Point) (hx : x ∈ S) : ∃ a : ℕ, Odd a ∧ t < ‖avg (2^j * a) f x‖ := by
    obtain ⟨n,⟨a,ha,rfl⟩,he⟩ := (lt_maximal_iff hval hf x t).mp (hS hx)
    exact ⟨a,ha,he⟩
  choose! a ha using hw
  rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos ht)]
  exact selected_weak hC h j hf ht S a (fun x hx ↦ (ha x hx).1) (fun x hx ↦ (ha x hx).2)

end Odd4.Weighted.Coset
