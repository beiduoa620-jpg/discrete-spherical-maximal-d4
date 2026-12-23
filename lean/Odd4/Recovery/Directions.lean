module

public import Odd4.Recovery.Transform
public import Odd4.Recovery.Separate
public import Odd4.Recovery.Density

/-!
# Common directions and a dense transformed set

Keep vertices admitting a fixed independent tuple of good directions.
The positive determinant factor `D` scales both the new coordinates
and the ordinates, so every congruence of step `L` gives a congruence
of step `D*L` in a coordinate direction.
-/

@[expose] public section

namespace Odd4.Recovery

open Finset Matrix Function

variable {R H : ℕ} {X : Finset Point} {n : Point → ℕ}

/-- There are at most `H^48` possible tuples. -/
theorem fixed_directions (hH : 2 ≤ H) (hX : X.Nonempty)
    (hfull : ∀ x ∈ X, FullAt R H X n x) :
    ∃ (u : Fin 4 → Point) (W : Finset Point), (Matrix.of u).det ≠ 0 ∧
      W ⊆ X ∧ W.Nonempty ∧ X.card ≤ H^48 * W.card ∧
      ∀ x ∈ W, ∀ i, Good R H X n x (u i) := by
  let choices := Fintype.piFinset (fun _ : Fin 4 => cube H)
  have hcube : (cube H).card ≤ H^12 := by
    have hcard : (cube H).card = (window H).card ^ 4 := by
      unfold cube
      rw [Fintype.card_piFinset]
      simp [window]
    rw [hcard, card_window]
    have hh : 2*H + 1 ≤ H^3 := by
      have h : 4 ≤ H^2 := by nlinarith
      rw [pow_succ]
      exact le_trans (show 2*H+1 ≤ 4*H by omega) (Nat.mul_le_mul_right _ h)
    exact (Nat.pow_le_pow_left hh 4).trans (by rw [← pow_mul])
  have hchoices : choices.card ≤ H^48 := by
    unfold choices
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    exact (Nat.pow_le_pow_left hcube 4).trans (by rw [← pow_mul])
  let P (x : Point) (u : Fin 4 → Point) :=
    (Matrix.of u).det ≠ 0 ∧ ∀ i, Good R H X n x (u i)
  have hlabels (x : Point) (hx : x ∈ X) : ∃ u ∈ choices, P x u := by
    obtain ⟨u,hdet,hu⟩ := hfull _ hx
    exact ⟨u,Fintype.mem_piFinset.mpr (fun i => (hu i).2.1),hdet,hu⟩
  obtain ⟨u,_,W,hsub,hcard,hall⟩ := select_label hX hchoices P hlabels
  have hw := nonempty_of_card_bound (card_pos.mpr hX) hcard
  obtain ⟨x,hx⟩ := hw
  exact ⟨u,W,(hall x hx).1,hsub,⟨x,hx⟩,hcard,fun x hx => (hall x hx).2⟩

namespace Transform

variable {u : Fin 4 → Point} {T : Mat} {D : ℤ} {f : Point → ℤ}
variable (h : Transform H u T D)

include h

lemma step (x : Point) (i : Fin 4) (L : ℕ) :
    T *ᵥ (x + L • u i) =
      update (T *ᵥ x) i ((T *ᵥ x) i + D * L) := by
  rw [mulVec_add,mulVec_smul]
  funext j
  by_cases hji : j = i
  · subst j
    simp [h.direction,nsmul_eq_mul,mul_comm]
  · simp [h.direction,hji]

lemma image_box (hH : 2 ≤ H) (hx : ∀ x ∈ X, InBox R x) :
    X.image T.mulVec ⊆ cube (H^12 * R) := by
  intro y hy
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hy
  apply mem_cube.mpr
  intro i
  apply abs_le.mp
  have hu (j : Fin 4) : |T i j * x j| ≤ (H : ℤ)^9 * R := by
    rw [abs_mul]
    have hxx : |x j| ≤ (R : ℤ) := by
      rw [abs_of_nonneg (hx _ hx' j).1]
      exact (hx _ hx' j).2.le
    exact mul_le_mul (h.entries i j) hxx (abs_nonneg _) (by positivity)
  have h₄ : (4 : ℤ) ≤ (H : ℤ)^3 := by
    exact le_trans (by decide : (4 : ℤ) ≤ 2^3)
      (pow_le_pow_left₀ (by decide) (by exact_mod_cast hH) _)
  calc
    |(T *ᵥ x) i| ≤ ∑ j, |T i j * x j| := abs_sum_le_sum_abs (fun j => T i j * x j) univ
    _ ≤ ∑ _ : Fin 4, (H : ℤ)^9 * R := sum_le_sum (fun j _ => hu j)
    _ = 4 * ((H : ℤ)^9 * R) := by simp
    _ ≤ (H : ℤ)^3 * ((H : ℤ)^9 * R) :=
      mul_le_mul_of_nonneg_right h₄ (by positivity)
    _ = _ := by push_cast; ring

lemma image_values (hH : 2 ≤ H) (hn : ∀ x ∈ X, n x ≤ 4 * R^2)
    (hlink : ∀ x ∈ X, f (T *ᵥ x) = D * (n x : ℤ)) :
    ∀ y ∈ X.image T.mulVec, Size (H^12) R 1 2 (f y) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  have hD := h.positive
  have h₄ : (4 : ℤ) ≤ (H : ℤ)^3 :=
    le_trans (by decide : (4 : ℤ) ≤ 2^3)
      (pow_le_pow_left₀ (by decide) (by exact_mod_cast hH) _)
  unfold Size
  rw [hlink _ hx,abs_of_nonneg (by positivity),pow_one,Nat.cast_pow]
  calc
    _ ≤ (H : ℤ)^9 * (4 * (R : ℤ)^2) :=
      mul_le_mul h.factor (by exact_mod_cast hn _ hx) (by positivity) (by positivity)
    _ ≤ (H : ℤ)^9 * ((H : ℤ)^3 * R^2) := by gcongr
    _ = _ := by ring

lemma rich (hH : 2 ≤ H) {W : Finset Point} (hw : W ⊆ X)
    (hgood : ∀ x ∈ W, ∀ i, Good R H X n x (u i))
    (hlink : ∀ x ∈ X, f (T *ᵥ x) = D * (n x : ℤ)) :
    ∀ i, Rich (H^12) R (X.image T.mulVec) (W.image T.mulVec) f i := by
  intro i z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  have hD := h.positive
  refine (hgood _ hx i).2.2.trans (Nat.mul_le_mul_left _ ?_)
  apply card_le_card_of_injOn (fun L : ℕ => (T *ᵥ x) i + D * (L : ℤ))
  · intro L hL
    obtain ⟨_,hg,hx',hd⟩ := mem_steps.mp hL
    apply mem_partners.mpr
    rw [mem_axis, ← h.step, add_sub_cancel_left,update_eq_self,hlink _ hx',hlink _ (hw hx),
      ← mul_sub]
    refine ⟨mem_image_of_mem _ hx',?_,mul_dvd_mul_left D hd⟩
    have hh : H ≤ H^12 := by simpa using pow_le_loss (by omega : 1 ≤ H) (by decide : 1 ≤ 12)
    have hL' : (L : ℤ) ≤ D * L := le_mul_of_one_le_left (by positivity) (by omega)
    exact le_trans (show (R : ℤ) ≤ (H : ℤ) * L by exact_mod_cast hg.le)
      (mul_le_mul (by exact_mod_cast hh) hL' (by positivity) (by positivity))
  · intro L _ M _ he
    exact Int.ofNat_inj.mp (mul_left_cancel₀ hD.ne' (add_left_cancel he))

end Transform

/-- The four coordinate projections of the image of the retained set
are small, since each such line has many points in the ambient image. -/
theorem rich_density {Y W : Finset Point} {f : Point → ℤ}
    (hH : 2 ≤ H) (hw : W.Nonempty) (hcard : Y.card ≤ H^48 * W.card)
    (hr : ∀ i, Rich (H^12) R Y W f i) :
    R^4 ≤ H^256 * W.card := by
  have hp (i : Fin 4) : R * (W.image (omitCoord i)).card ≤ H^60 * W.card := by
    have hstep : R * (W.image (omitCoord i)).card ≤ H^12 * Y.card := by
      apply projection_bound (omitCoord i)
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      rw [← axis_card]
      exact (hr i x hx).trans (Nat.mul_le_mul_left _ (card_filter_le _ _))
    exact hstep.trans ((Nat.mul_le_mul_left _ hcard).trans (by rw [← mul_assoc,← pow_add]))
  have h₁₆ : 16 ≤ H^4 := le_trans (by decide : 16 ≤ 2^4) (Nat.pow_le_pow_left hH _)
  refine (density_of_projections (by positivity : 0 < H^60) hw hp).trans ?_
  exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h₁₆) 4).trans
    (by rw [← pow_add,← pow_mul]))

end Odd4.Recovery
