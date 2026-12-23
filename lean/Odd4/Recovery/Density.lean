module

public import Odd4.Recovery.Axes

/-!
# Density from four small projections

Prune the four coordinate directions in turn, keeping at least half of
the current points at each step. Starting at one surviving point, undo
the four pruning steps in reverse order. Each step creates many choices
of a coordinate which has so far been fixed. Thus the branches through
different starting points at that step have disjoint endpoints.
-/

@[expose] public section

namespace Odd4.Recovery

open Finset Function

variable {R B : ℕ} {X S T : Finset Point}

private lemma prune_one (hB : 0 < B) (i : Fin 4)
    (hproj : R * (X.image (omitCoord i)).card ≤ B * X.card)
    (hS : S ⊆ X) (hsize : X.card ≤ 8 * S.card) :
    ∃ T : Finset Point, T ⊆ S ∧ S.card ≤ 2 * T.card ∧
      ∀ y ∈ T, R ≤ (16 * B) * (axis S i y).card := by
  have hcount : 2 * R * (S.image (omitCoord i)).card ≤ (16*B) * S.card := by
    calc
      _ = 2 * (R * (S.image (omitCoord i)).card) := mul_assoc _ _ _
      _ ≤ 2 * (R * (X.image (omitCoord i)).card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_le_card (image_subset_image hS)))
      _ ≤ 2 * (B * (8 * S.card)) :=
        Nat.mul_le_mul_left _ (hproj.trans (Nat.mul_le_mul_left _ hsize))
      _ = _ := by ring
  simpa only [axis_card] using prune_fibers (omitCoord i) (by positivity : 0 < 16*B) hcount

/-- Expand a family of points which still agree in coordinates `0,...,i`
by freeing coordinate `i`. -/
private lemma extend_axis {K : ℕ} (i : Fin 4) (x : Point)
    (hdeg : ∀ y ∈ T, R ≤ K * (axis S i y).card)
    (hfix : ∀ y ∈ T, ∀ j ≤ i, y j = x j) :
    ∃ U : Finset Point, U ⊆ S ∧ R * T.card ≤ K * U.card ∧
      ∀ y ∈ U, ∀ j < i, y j = x j := by
  let P := T.image (omitCoord i)
  let U := S.filter fun y => omitCoord i y ∈ P
  have hp : P.card = T.card := by
    apply card_image_of_injOn
    intro y hy z hz he
    exact eq_of_omitCoord_eq he ((hfix _ hy i le_rfl).trans (hfix _ hz i le_rfl).symm)
  refine ⟨U,filter_subset _ _,?_,?_⟩
  · rw [← hp]
    apply projection_bound (omitCoord i)
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    have heq : (U.filter fun w => omitCoord i w = omitCoord i y) =
        S.filter (fun w => omitCoord i w = omitCoord i y) := by
      ext w
      simp only [U,mem_filter]
      refine ⟨fun h => ⟨h.1.1,h.2⟩, ?_⟩
      rintro ⟨hw,he⟩
      exact ⟨⟨hw, by rw [he]; exact mem_image_of_mem _ hy⟩,he⟩
    rw [heq, ← axis_card]
    exact hdeg _ hy
  · intro y hy j hj
    obtain ⟨z,hz,he⟩ := mem_image.mp (mem_filter.mp hy).2
    have h := congrFun he j
    simp only [omitCoord, update_of_ne hj.ne] at h
    exact h.symm.trans (hfix _ hz _ hj.le)

private lemma branch_count {k K t u : ℕ} (ht : R^k ≤ K^k * t) (hu : R * t ≤ K * u) :
    R^(k+1) ≤ K^(k+1) * u := by
  calc
    _ = R * R^k := pow_succ' _ _
    _ ≤ R * (K^k * t) := Nat.mul_le_mul_left _ ht
    _ = K^k * (R * t) := by ring
    _ ≤ K^k * (K * u) := Nat.mul_le_mul_left _ hu
    _ = _ := by ring

/-- A dimension-four form of the projection inequality, allowing
a fixed constant loss. The integer `B` absorbs the loss at each axis. -/
theorem density_of_projections (hB : 0 < B) (hX : X.Nonempty)
    (hproj : ∀ i, R * (X.image (omitCoord i)).card ≤ B * X.card) :
    R^4 ≤ (16*B)^4 * X.card := by
  obtain ⟨Y₁, h₁, h₁c, d₀⟩ := prune_one hB 0 (hproj 0) (Subset.refl _) (by omega)
  obtain ⟨Y₂, h₂, h₂c, d₁⟩ := prune_one hB 1 (hproj 1) h₁ (by omega)
  obtain ⟨Y₃, h₃, h₃c, d₂⟩ := prune_one hB 2 (hproj 2) (h₂.trans h₁) (by omega)
  obtain ⟨Y₄, _, h₄c, d₃⟩ := prune_one hB 3 (hproj 3) (h₃.trans (h₂.trans h₁)) (by omega)
  have hn := card_pos.mpr hX
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Y₄.card by omega)
  obtain ⟨T₃,t₃,b₃,f₃⟩ := extend_axis (T := {x}) 3 x
    (fun y hy => d₃ y (by rwa [mem_singleton.mp hy])) (by simp)
  obtain ⟨T₂,t₂,b₂,f₂⟩ := extend_axis (T := T₃) 2 x (fun y hy => d₂ y (t₃ hy))
    (fun y hy j _ => f₃ _ hy j (by omega))
  obtain ⟨T₁,t₁,b₁,f₁⟩ := extend_axis (T := T₂) 1 x (fun y hy => d₁ y (t₂ hy))
    (fun y hy j _ => f₂ _ hy j (by omega))
  obtain ⟨T₀,t₀,b₀,_⟩ := extend_axis (T := T₁) 0 x (fun y hy => d₀ y (t₁ hy))
    (fun y hy j _ => f₁ _ hy j (by omega))
  have hinit : R^0 ≤ (16*B)^0 * ({x} : Finset Point).card := by simp
  have hend := branch_count (branch_count (branch_count (branch_count hinit b₃) b₂) b₁) b₀
  exact hend.trans (Nat.mul_le_mul_left _ (card_le_card t₀))

end Odd4.Recovery
