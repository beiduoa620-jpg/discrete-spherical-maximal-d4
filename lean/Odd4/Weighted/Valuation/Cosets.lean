module

public import Odd4.Weighted.Statement
public import Odd4.Jacobi.Even

/-!
# The cosets of the iterated doubling map

For a finite set E only the cosets represented in E are needed. Pick one
representative for every coset as a function of the coset itself. Two different
representatives give disjoint copies of the lattice, so summing the restricted
energies costs no factor depending on the number of cosets.
-/

@[expose] public section

noncomputable section

namespace Odd4.Weighted.Coset

open Finset Function

theorem embedding_add (j : ℕ) (x y : Point) :
    UEmbedding j (x+y) = UEmbedding j x + UEmbedding j y := by
  simp only [UEmbedding_apply]
  induction j with
  | zero => rfl
  | succ j ih => simp only [iterate_succ_apply', ih, map_add]

theorem embedding_sub (j : ℕ) (x y : Point) :
    UEmbedding j (x-y) = UEmbedding j x - UEmbedding j y := by
  simp only [UEmbedding_apply]
  induction j with
  | zero => rfl
  | succ j ih => simp only [iterate_succ_apply', ih, map_sub]

@[simp] theorem embedding_zero (j : ℕ) : UEmbedding j 0 = 0 := by
  simpa only [sub_self] using embedding_sub j 0 0

/-- Parametrization of one coset. -/
def shift (j : ℕ) (b x : Point) : Point := b + UEmbedding j x

theorem shift_injective (j : ℕ) (b : Point) : Injective (shift j b) :=
  fun _ _ e ↦ (UEmbedding j).injective (add_left_cancel e)

theorem shift_sub (j : ℕ) (b x y : Point) :
    shift j b x - UEmbedding j y = shift j b (x-y) := by
  rw [shift, shift, embedding_sub, add_sub_assoc]

theorem shift_shift (j : ℕ) (b x y : Point) :
    shift j (shift j b x) y = shift j b (x+y) := by
  rw [shift, shift, shift, embedding_add, add_assoc]

theorem same_coset (j : ℕ) (b x : Point) :
    Set.range (shift j (shift j b x)) = Set.range (shift j b) := by
  ext y
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨x+z,(shift_shift _ _ _ _).symm⟩
  · rintro ⟨z,rfl⟩
    exact ⟨z-x,by rw [shift_shift, add_sub_cancel]⟩

/-- Representative shared by the points in a coset. -/
def base (j : ℕ) (x : Point) : Point := (Set.range_nonempty (shift j x)).some

theorem base_shift (j : ℕ) (b x : Point) : base j (shift j b x) = base j b := by
  have h {S T : Set Point} (hs : S.Nonempty) (ht : T.Nonempty) (e : S = T) :
      hs.some = ht.some := by subst T; rfl
  exact h _ _ (same_coset j b x)

theorem exists_position (j : ℕ) (x : Point) : ∃ z, shift j (base j x) z = x := by
  have hb : base j x ∈ Set.range (shift j x) := (Set.range_nonempty _).some_mem
  obtain ⟨z,hz⟩ := hb
  exact ⟨-z,by rw [← hz, shift_shift, add_neg_cancel, shift, embedding_zero, add_zero]⟩

def position (j : ℕ) (x : Point) : Point := (exists_position j x).choose

@[simp] theorem shift_position (j : ℕ) (x : Point) : shift j (base j x) (position j x) = x :=
  (exists_position j x).choose_spec

theorem base_image {j : ℕ} {E : Finset Point} {b : Point} (hb : b ∈ E.image (base j)) :
    base j b = b := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hb
  exact (base_shift j (base j x) (position j x)).symm.trans
    (congrArg (base j) (shift_position j x))

theorem coset_inj (j : ℕ) (E S : Finset Point) :
    Set.InjOn (fun z : Point × Point ↦ shift j z.1 z.2) ↑(E.image (base j) ×ˢ S) := by
  rintro ⟨b,x⟩ h₁ ⟨c,y⟩ h₂ e
  have h : b = c := by
    have h' := congrArg (base j) (show shift j b x = shift j c y from e)
    rwa [base_shift, base_shift, base_image (mem_product.mp h₁).1,
      base_image (mem_product.mp h₂).1] at h'
  subst c
  exact Prod.ext rfl (shift_injective j b e)

theorem energy_sum (j : ℕ) (E : Finset Point) {f : Point → ℂ}
    (hf : Summable (fun y ↦ ‖f y‖ ^ 2)) :
    (∑ b ∈ E.image (base j), ∑' z, ‖f (shift j b z)‖ ^ 2) ≤ ∑' y, ‖f y‖ ^ 2 := by
  have h (b : Point) (_ : b ∈ E.image (base j)) :
      Summable (fun z ↦ ‖f (shift j b z)‖ ^ 2) := hf.comp_injective (shift_injective j b)
  rw [← Summable.tsum_finsetSum h]
  apply Real.tsum_le_of_sum_le (fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
  intro S
  rw [sum_comm, ← sum_product']
  have h₀ := hf.sum_le_tsum ((E.image (base j) ×ˢ S).image
    (fun z : Point × Point ↦ shift j z.1 z.2)) (fun _ _ ↦ sq_nonneg _)
  rwa [sum_image (coset_inj j E S)] at h₀

/-- Add a finite estimate on the cosets without any index loss. -/
theorem transfer (j : ℕ) (E : Finset Point) {f : Point → ℂ}
    (hf : Summable (fun y ↦ ‖f y‖ ^ 2)) {C : ℝ} (hC : 0 ≤ C) (g : Point → ℝ)
    (h : ∀ b : Point, ∀ S : Finset Point, (∀ z ∈ S, shift j b z ∈ E) →
      (∑ z ∈ S, g (shift j b z)) ≤ C * ∑' z, ‖f (shift j b z)‖ ^ 2) :
    (∑ x ∈ E, g x) ≤ C * ∑' y, ‖f y‖ ^ 2 := by
  have hm : ∀ x ∈ E, base j x ∈ E.image (base j) := fun _ hx ↦ mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (energy_sum j E hf) hC)
  rw [mul_sum]
  refine sum_le_sum fun b _ ↦ ?_
  let T := E.filter fun x ↦ base j x = b
  have hp (x : Point) (hx : x ∈ T) : shift j b (position j x) = x := by
    rw [← (mem_filter.mp hx).2, shift_position]
  have hj : Set.InjOn (position j) ↑T := by
    intro x hx y hy hxy
    exact (hp x hx).symm.trans ((congrArg (shift j b) hxy).trans (hp y hy))
  have he (z : Point) (hz : z ∈ T.image (position j)) : shift j b z ∈ E := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [hp x hx]
    exact (mem_filter.mp hx).1
  have hs := h b _ he
  rw [sum_image hj] at hs
  exact le_trans (le_of_eq (sum_congr rfl fun x hx ↦ by rw [hp x hx])) hs

end Odd4.Weighted.Coset
