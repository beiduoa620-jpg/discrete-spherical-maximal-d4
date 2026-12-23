module

public import Odd4.Geometry.Forms
public import Odd4.Recovery.Axes

/-!
# Hyperplanes with a primitive integer normal

If a primitive normal has a coordinate of absolute value `m`, a lattice
hyperplane in a cube of radius `R` has at most `(2(R+m)+1)^3/m` points.
Translate each solution by each of `m` vectors giving distinct residues of
the linear form, and erase that coordinate. Reduction modulo `m` determines
which translation was used. The remaining coordinates and the equation
then determine the original solution.
-/

@[expose] public section

namespace Odd4.Geometry

open Odd4.Recovery Finset Function

def Primitive (w : Point) : Prop := ∃ z : Point, lin w z = 1

variable {P R m g : ℕ} {w u : Point} {i : Fin 4} {S : Finset Point}

/-- Extract the positive gcd of the four coordinates, together with
an integral vector giving the Bézout identity for the primitive part. -/
lemma primitive_factor (hu : u ≠ 0) :
    ∃ (g : ℕ) (w : Point), 0 < g ∧ u = (g : ℤ) • w ∧ Primitive w := by
  let a : ℤ := Int.gcd (u 0) (u 1)
  let b : ℤ := Int.gcd (u 2) (u 3)
  let g := Int.gcd a b
  have hga : (g : ℤ) ∣ a := Int.gcd_dvd_left _ _
  have hgb : (g : ℤ) ∣ b := Int.gcd_dvd_right _ _
  have hdiv (i : Fin 4) : (g : ℤ) ∣ u i := by
    fin_cases i
    · exact hga.trans (Int.gcd_dvd_left _ _)
    · exact hga.trans (Int.gcd_dvd_right _ _)
    · exact hgb.trans (Int.gcd_dvd_left _ _)
    · exact hgb.trans (Int.gcd_dvd_right _ _)
  choose w hw using hdiv
  have heq : u = (g : ℤ) • w := funext hw
  have hg : 0 < g := Nat.pos_of_ne_zero fun h => hu (by rw [heq,h]; simp)
  let z : Point :=
    ![Int.gcdA (u 0) (u 1) * Int.gcdA a b, Int.gcdB (u 0) (u 1) * Int.gcdA a b,
      Int.gcdA (u 2) (u 3) * Int.gcdB a b, Int.gcdB (u 2) (u 3) * Int.gcdB a b]
  have hlin : lin u z = g := by
    have ha : a = _ := Int.gcd_eq_gcd_ab (u 0) (u 1)
    have hb : b = _ := Int.gcd_eq_gcd_ab (u 2) (u 3)
    have hg' : (g : ℤ) = _ := Int.gcd_eq_gcd_ab a b
    unfold lin
    rw [Fin.sum_univ_four]
    simp [z]
    linear_combination -(Int.gcdA a b) * ha - (Int.gcdB a b) * hb - hg'
  refine ⟨g,w,hg,heq,z,?_⟩
  rw [heq,lin_smul_left] at hlin
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hg.ne')
    (hlin.trans (mul_one _).symm)

lemma normal_factor (hu : u ≠ 0) :
    ∃ (m g : ℕ) (w : Point) (i : Fin 4),
      0 < m ∧ 0 < g ∧ w ∈ cube m ∧ |w i| = m ∧ u = (g : ℤ) • w ∧ Primitive w := by
  obtain ⟨g,w,hg,heq,hp⟩ := primitive_factor hu
  obtain ⟨i,_,hmax⟩ := exists_max_image univ (fun j => |w j|) univ_nonempty
  have hw : w ≠ 0 := fun h => hu (by rw [heq,h,smul_zero])
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
  have hi := (abs_pos.mpr (show w j ≠ 0 from hj)).trans_le (hmax j (mem_univ _))
  refine ⟨(w i).natAbs,g,w,i,Int.natAbs_pos.mpr (abs_pos.mp hi),
    hg,?_,(Int.natCast_natAbs _).symm,heq,hp⟩
  rw [mem_cube,Int.natCast_natAbs]
  exact fun k => abs_le.mp (hmax k (mem_univ _))

private lemma omitted_lin (w x : Point) (i : Fin 4) :
    lin w (omitCoord i x) = lin w x - x i * w i := by
  have he : omitCoord i x = x - x i • unit i := by
    funext j
    by_cases hji : j = i
    · subst j
      simp [omitCoord]
    · simp [omitCoord,hji,unit_apply]
  rw [he,lin_sub,lin_smul,lin_unit]

private lemma coordinate_inj {x y : Point} (hi : w i ≠ 0)
    (he : omitCoord i x = omitCoord i y) (hl : lin w x = lin w y) : x = y := by
  have h := congrArg (lin w) he
  rw [omitted_lin, omitted_lin,hl] at h
  exact eq_of_omitCoord_eq he (mul_right_cancel₀ hi (sub_right_inj.mp h))

theorem hyperplane_count (hm : 0 < m) (hw : Primitive w) (hi : |w i| = m)
    {c : ℤ} (hbox : S ⊆ cube R) (he : ∀ x ∈ S, lin w x = c) :
    m * S.card ≤ (window (R+m)).card ^ 3 := by
  obtain ⟨z,hz⟩ := hw
  have hm₀ : (0 : ℤ) < m := by exact_mod_cast hm
  have hwi : w i ≠ 0 := abs_pos.mp (hi.trans_gt hm₀)
  have hmd : (m : ℤ) ∣ w i := by rw [← hi,← Int.natCast_natAbs,Int.natCast_dvd]
  obtain ⟨b,hb⟩ := hmd
  let q (t : ℕ) : Point := fun j => (t : ℤ) * z j / m
  let shift (t : ℕ) : Point := (t : ℤ) • z - (m : ℤ) • q t
  have hshift (t : ℕ) (j : Fin 4) : 0 ≤ shift t j ∧ shift t j < (m : ℤ) := by
    have heq : shift t j = ((t : ℤ) * z j) % m := by
      change (t : ℤ) * z j - m * ((t : ℤ) * z j / m) = _
      rw [Int.emod_def]
    rw [heq]
    exact ⟨Int.emod_nonneg _ hm₀.ne',Int.emod_lt_of_pos _ hm₀⟩
  have hlin (t : ℕ) (x : Point) (hx : x ∈ S) :
      lin w (x + shift t) = c + t - (m : ℤ) * lin w (q t) := by
    unfold shift
    rw [lin_add,lin_sub,lin_smul,lin_smul,hz,he _ hx]
    ring
  have hres (t : ℕ) (ht : t ∈ range m) (x : Point) (hx : x ∈ S) :
      (lin w (omitCoord i (x+shift t)) - c) % (m : ℤ) = t := by
    rw [omitted_lin,hlin t x hx,hb]
    rw [show c + (t : ℤ) - m * lin w (q t) - (x + shift t) i * (m * b) - c =
      (t : ℤ) - m * (lin w (q t) + (x + shift t) i * b) by ring]
    rw [Int.sub_mul_emod_self_left, Int.emod_eq_of_lt (by positivity)
      (by exact_mod_cast mem_range.mp ht)]
  rw [show m*S.card = (range m ×ˢ S).card by rw [card_product,card_range]]
  refine le_trans ?_ (cardinal_omitCoord (X := cube (R+m)) (Subset.refl _) i)
  apply card_le_card_of_injOn (fun a : ℕ × Point => omitCoord i (a.2 + shift a.1))
  · rintro ⟨t,x⟩ hx
    apply mem_image_of_mem
    apply mem_cube.mpr
    intro j
    have hx' := mem_cube.mp (hbox (mem_product.mp hx).2) j
    dsimp only at hx'
    have := hshift t j
    change _ ≤ x j + shift t j ∧ x j + shift t j ≤ _
    omega
  · rintro ⟨t,x⟩ hx ⟨s,y⟩ hy hxy
    obtain ⟨ht,hx'⟩ := mem_product.mp hx
    obtain ⟨hs,hy'⟩ := mem_product.mp hy
    have ht' := hres _ ht _ hx'
    have hs' := hres _ hs _ hy'
    change omitCoord i (x + shift t) = omitCoord i (y + shift s) at hxy
    have hts : t = s := by
      apply Int.ofNat_inj.mp
      exact ht'.symm.trans ((congrArg (fun v => (lin w v - c) % (m : ℤ)) hxy).trans hs')
    subst s
    have h₁ := (hlin _ _ hx').trans (hlin t _ hy').symm
    exact Prod.ext rfl (add_right_cancel (coordinate_inj hwi hxy h₁))

private lemma card_cube (t : ℕ) : (cube t).card = (2*t+1)^4 := by
  unfold cube
  rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
  rw [← card_window]
  rfl

lemma shell_bound (hm : 0 < m) : (cube m \ cube (m-1)).card ≤ 80*m^3 := by
  have hsub : cube (m-1) ⊆ cube m := by
    intro x hx
    apply mem_cube.mpr
    intro i
    have := mem_cube.mp hx i
    omega
  rw [card_sdiff_of_subset hsub,card_cube,card_cube]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.succ_sub_one,Nat.succ_eq_add_one]
  have he : (2*(k+1)+1)^4 = (2*k+1)^4 + 64*(k+1)^3 + 16*(k+1) := by ring
  have ht : k+1 ≤ (k+1)^3 := by
    simpa using pow_le_loss (show 1 ≤ k+1 by omega) (by decide : 1 ≤ 3)
  omega

end Odd4.Geometry
