module

public import Odd4.Geometry.Polynomial
public import Odd4.Geometry.NormalSum

/-!
# The two incidence alternatives

A definite plane for the complementary form gives a uniform bound for
the number of centers. Otherwise the original form has a definite plane.
For the complementary form we then use the mixed estimate outside the
exceptional inputs and a second moment on the exceptional set. A zero
complementary matrix leads instead to the primitive-normal estimate.
-/

@[expose] public section

namespace Odd4.Geometry

open Odd4.Recovery Finset

/-- The high-threshold incidence bounds. A fixed input is omitted, and
the squared counts are summed on the exceptional subset `W`. -/
def HighCounts (P R : ℕ) (E Y : Finset Point) (n : Point → ℕ) : Prop :=
  ∃ (z : Point) (W : Finset Point), W ⊆ Y ∧
    (∀ y ∈ Y, y ≠ z → y ∉ W → (centers E n y).card^2 ≤ P^800 * R^5) ∧
    (∑ y ∈ W, (centers E n y).card^2) ≤ P^800 * R^7 * R.sqrt

variable {P R : ℕ} {E Y : Finset Point} {n : Point → ℕ} {A : Form}
variable {u v l : Point} {c d : ℤ}

private lemma reciprocal_count (E W : Finset Point) (n : Point → ℕ) :
    (∑ y ∈ W, (centers E n y).card) =
      ∑ x ∈ E, (W.filter (fun y => Q (x-y) = (n x : ℤ))).card := by
  simp only [centers,card_filter]
  exact sum_comm

namespace Choice

variable (h : Choice P R E n A l c d)
include h

private lemma card_bound : E.card ≤ P^4 * R^4 := by
  have hw : (window R).card ≤ P * R := by simpa using h.budget.window_bound 0
  have hc : (cube R).card = (window R).card ^ 4 := by
    unfold cube
    rw [Fintype.card_piFinset]
    simp [window]
  refine (card_le_card h.box).trans ?_
  rw [hc,← mul_pow]
  exact Nat.pow_le_pow_left hw _

/-- If the complementary matrix vanishes, all incidences are linear
equations in the center. The normal can vanish at at most one input. -/
private lemma linear_case (hy : ∀ y ∈ Y, VecSize P R 1 1 y)
    (hz : complement d A = 0) : HighCounts P R E Y n := by
  have hex : ∃ z : Point, ∀ y, y ≠ z → normal d l y ≠ 0 := by
    by_cases hm : ∃ z, normal d l z = 0
    · obtain ⟨z,hz⟩ := hm
      exact ⟨z,fun y hne he => hne (h.normal_injective (he.trans hz.symm))⟩
    · exact ⟨0,fun y _ he => hm ⟨y,he⟩⟩
  obtain ⟨z,hz'⟩ := hex
  have he (y : Point) (_ : y ∈ Y.erase z) (x : Point) (hx : x ∈ centers E n y) :
      lin (normal d l y) x = d * Q y - c := by
    have hc := h.center_identity hx
    rw [hz,show bil 0 x x = 0 by simp [bil]] at hc
    linear_combination -hc
  obtain ⟨W,hw,hpoint,hsum⟩ := normal_counts h.budget (centers E n) h.normal_injective
    (Y := Y.erase z) (fun y hy => hz' y (mem_erase.mp hy).1)
    (fun y hy' => h.normal_size (hy _ (mem_erase.mp hy').2))
    (fun _ _ => (filter_subset _ _).trans h.box) he
  refine ⟨z,W,hw.trans (erase_subset _ _),?_,?_⟩
  · intro y hy hne hnot
    exact (hpoint _ (mem_erase.mpr ⟨hne,hy⟩) hnot).trans
      (Nat.mul_le_mul_right _ (pow_le_loss h.budget.one (by decide)))
  · exact hsum.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (pow_le_loss h.budget.one (by decide))))

private lemma constant_dot {y z : Point} (hy : lin (normal d l y) u = 0)
    (hz : lin (normal d l z) u = 0) : lin u y = lin u z := by
  rw [normal_lin,lin_comm y u] at hy
  rw [normal_lin,lin_comm z u] at hz
  exact mul_left_cancel₀ (mul_ne_zero (by decide : (2 : ℤ) ≠ 0) h.den.ne')
    (add_right_cancel (hy.trans hz.symm))

/-- With two independent kernel vectors, exceptional inputs satisfy
two fixed linear constraints. Each sphere meets them in a definite
binary section. -/
private lemma kernel_case (hy : ∀ y ∈ Y, VecSize P R 1 1 y)
    (ha : complement d A ≠ 0) (hk : HasKernelPair P R (complement d A)) :
    HighCounts P R E Y n := by
  obtain ⟨u,v,hu,hv,hi,hku,hkv⟩ := hk
  let W := Y.filter fun y => lin (normal d l y) u = 0 ∧ lin (normal d l y) v = 0
  have hw : W ⊆ Y := filter_subset _ _
  have hsection (x : Point) (hx : x ∈ E) :
      (W.filter fun y => Q (x-y) = (n x : ℤ)).card ≤ P^3 := by
    apply circle_count h.budget (n := n x) (h.center_size hx)
      (fun y hy' => hy y (hw (mem_filter.mp hy').1)) hu hv hi _ (fun _ hy => (mem_filter.mp hy).2)
    intro y hy' z hz'
    obtain ⟨hy₁,hy₂⟩ := (mem_filter.mp (mem_filter.mp hy').1).2
    obtain ⟨hz₁,hz₂⟩ := (mem_filter.mp (mem_filter.mp hz').1).2
    exact ⟨h.constant_dot hy₁ hz₁,h.constant_dot hy₂ hz₂⟩
  have hfirst : (∑ y ∈ W, (centers E n y).card) ≤ P^7 * R^4 := by
    rw [reciprocal_count]
    calc
      _ ≤ ∑ _ ∈ E, P^3 := sum_le_sum hsection
      _ = E.card * P^3 := by simp
      _ ≤ P^4 * R^4 * P^3 := Nat.mul_le_mul_right _ h.card_bound
      _ = _ := by ring
  refine ⟨0,W,hw,?_,?_⟩
  · intro y hy' _ hnot
    have heq := h.center_equation (hy y hy')
    have hbound : (centers E n y).card^2 ≤ P^689 * R^5 := by
      by_cases h₁ : lin (normal d l y) u = 0
      · have h₂ : lin (normal d l y) v ≠ 0 :=
          fun h₂ => hnot (mem_filter.mpr ⟨hy',h₁,h₂⟩)
        exact heq.mixed h.budget ha hv hkv (by rw [lin_neg_left]; exact neg_ne_zero.mpr h₂)
      · exact heq.mixed h.budget ha hu hku (by rw [lin_neg_left]; exact neg_ne_zero.mpr h₁)
    exact hbound.trans (Nat.mul_le_mul_right _ (pow_le_loss h.budget.one (by decide)))
  · have hsqrt : 1 ≤ R.sqrt := Nat.le_sqrt'.mpr (by simpa using h.budget.oneR)
    calc
      _ ≤ ∑ y ∈ W, P^384 * R^3 * (centers E n y).card := by
        refine sum_le_sum (fun y hy' => ?_)
        rw [pow_two]
        exact Nat.mul_le_mul_right _
          ((h.center_equation (hy _ (hw hy'))).crude h.budget (Or.inl ha))
      _ = P^384 * R^3 * (∑ y ∈ W, (centers E n y).card) := (Finset.mul_sum _ _ _).symm
      _ ≤ P^384 * R^3 * (P^7 * R^4) := Nat.mul_le_mul_left _ hfirst
      _ = P^(384+7) * R^7 := by rw [mul_mul_mul_comm,← pow_add,← pow_add]
      _ ≤ P^800 * R^7 := Nat.mul_le_mul_right _ (pow_le_loss h.budget.one (by decide))
      _ ≤ _ := Nat.le_mul_of_pos_right _ hsqrt

/-- Either the center equation has a definite restriction, or the
level equation has one and the high-threshold estimates hold. -/
theorem alternatives (hy : ∀ y ∈ Y, VecSize P R 1 1 y) :
    ((∀ s : ℤ, (level Y A l c s).card ≤ P^384 * R^3) ∧
      (∀ y ∈ Y, (centers E n y).card ≤ P^305 * R^2)) ∨
    ((∀ s : ℤ, (level Y A l c s).card ≤ P^305 * R^2) ∧
      HighCounts P R E Y n) := by
  by_cases hz : complement d A = 0
  · exact Or.inr ⟨fun s => (h.level_equation hy s).definite h.budget (h.plane_of_zero hz),
      h.linear_case hy hz⟩
  rcases plane_or_kernel h.budget.four h.complement_symm hz h.complement_size with hd | hk
  · exact Or.inl ⟨fun s => (h.level_equation hy s).crude h.budget h.nonconstant,
      fun y hy' => (h.center_equation (hy _ hy')).definite h.budget hd⟩
  · exact Or.inr ⟨fun s => (h.level_equation hy s).definite h.budget (h.plane_of_kernel hk),
      h.kernel_case hy hz hk⟩

end Choice
end Odd4.Geometry
