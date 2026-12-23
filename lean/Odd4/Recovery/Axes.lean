module

public import Odd4.Recovery.Statement
public import Odd4.Recovery.Fibers

/-!
# Projections and coordinate lines

A line parallel to coordinate `i` is indexed by the point obtained by
setting coordinate `i` equal to zero. The other three coordinates determine
this index. We record counting statements in terms of the set `axis S i x`
of allowed coordinate values.
-/

@[expose] public section

namespace Odd4.Recovery

open Finset Function

/-- Set coordinate `i` equal to zero. -/
def omitCoord (i : Fin 4) (x : Point) : Point := update x i 0

/-- The coordinates of the points of `S` on the line through `x` parallel to axis `i`. -/
def axis (S : Finset Point) (i : Fin 4) (x : Point) : Finset ℤ :=
  (S.filter fun y => omitCoord i y = omitCoord i x).image (fun y => y i)

variable {X Y : Finset Point} {x y : Point} {i j : Fin 4} {s t : ℤ} {R B M : ℕ}

@[simp] theorem omitCoord_update (i : Fin 4) (x : Point) (t : ℤ) :
    omitCoord i (update x i t) = omitCoord i x := update_idem _ _ _

@[simp] theorem update_omitCoord (i : Fin 4) (x : Point) (t : ℤ) :
    update (omitCoord i x) i t = update x i t := update_idem _ _ _

theorem update_eq_of_omitCoord_eq (h : omitCoord i y = omitCoord i x) (t : ℤ) :
    update y i t = update x i t := by
  rw [← update_omitCoord i y, h, update_omitCoord]

theorem eq_of_omitCoord_eq (h : omitCoord i y = omitCoord i x) (hy : y i = x i) :
    y = x := by
  have h' := update_eq_of_omitCoord_eq h (y i)
  rw [update_eq_self, hy, update_eq_self] at h'
  exact h'

@[simp] theorem mem_axis : t ∈ axis X i x ↔ update x i t ∈ X := by
  rw [axis, mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨hy,h⟩ := mem_filter.mp hy
    rw [← update_eq_of_omitCoord_eq h, update_eq_self]
    exact hy
  · intro h
    exact ⟨update x i t, mem_filter.mpr ⟨h,omitCoord_update _ _ _⟩, update_self _ _ _⟩

@[simp] theorem axis_update (X : Finset Point) (i : Fin 4) (x : Point) (s : ℤ) :
    axis X i (update x i s) = axis X i x := by
  ext t
  simp only [mem_axis, update_idem]

theorem axis_mono (h : X ⊆ Y) (i : Fin 4) (x : Point) : axis X i x ⊆ axis Y i x :=
  fun _ ht => mem_axis.mpr (h (mem_axis.mp ht))

theorem axis_card (X : Finset Point) (i : Fin 4) (x : Point) :
    (axis X i x).card = (X.filter fun y => omitCoord i y = omitCoord i x).card := by
  apply card_image_of_injOn
  intro y hy z hz h
  exact eq_of_omitCoord_eq ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm) h

theorem axis_in_window (h : X ⊆ cube M) (i : Fin 4) (x : Point) : axis X i x ⊆ window M := by
  intro t ht
  have h' := mem_cube.mp (h (mem_axis.mp ht)) i
  rw [update_self] at h'
  exact mem_window.mpr (abs_le.mpr h')

theorem cardinal_omitCoord (h : X ⊆ cube M) (i : Fin 4) :
    (X.image (omitCoord i)).card ≤ (window M).card ^ 3 := by
  let F (j : Fin 4) := if j = i then ({0} : Finset ℤ) else window M
  have hsub : X.image (omitCoord i) ⊆ Fintype.piFinset F := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [Fintype.mem_piFinset]
    intro j
    by_cases hji : j = i
    · simp [F,omitCoord,hji]
    · have hx' := mem_cube.mp (h hx) j
      simpa [F,omitCoord,hji] using abs_le.mpr hx'
  have hcard : (Fintype.piFinset F).card = (window M).card ^ 3 := by
    rw [Fintype.card_piFinset, ← prod_erase_mul _ _ (mem_univ i)]
    have heq : ∏ j ∈ univ.erase i, (F j).card = ∏ _ ∈ univ.erase i, (window M).card := by
      exact prod_congr rfl (fun j hj => by simp [F,(mem_erase.mp hj).1])
    rw [heq, prod_const, card_erase_of_mem (mem_univ i)]
    simp [F]
  exact (card_le_card hsub).trans hcard.le

/-- In a dense set, at least half of the points are on long coordinate lines
in any one prescribed direction. -/
theorem dense_axis (hB : 8 ≤ B) (hR : 1 ≤ R) (hwin : X ⊆ cube (B*R))
    (hd : R^4 ≤ B * X.card) (i : Fin 4) :
    ∃ Y : Finset Point, Y ⊆ X ∧ X.card ≤ 2 * Y.card ∧
      ∀ x ∈ Y, R ≤ B^8 * (axis X i x).card := by
  have hproj : (X.image (omitCoord i)).card ≤ (B^2 * R)^3 :=
    (cardinal_omitCoord hwin i).trans (Nat.pow_le_pow_left
      (card_window_mul (by omega) hR) _)
  have hcount : 2 * R * (X.image (omitCoord i)).card ≤ B^8 * X.card := by
    calc
      _ ≤ 2 * R * (B^2 * R)^3 := Nat.mul_le_mul_left _ hproj
      _ = 2 * B^6 * R^4 := by ring
      _ ≤ B * B^6 * (B * X.card) := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hd
      _ = B^8 * X.card := by ring
  simpa only [axis_card] using prune_fibers (omitCoord i) (by positivity : 0 < B^8) hcount

end Odd4.Recovery
