module

public import Odd4.Geometry.Plane
public import Odd4.Recovery.Fibers

/-!
# Four-dimensional counts by projection to two coordinates

Choose a nonzero coordinate minor of the two slicing directions `u,v`.
After clearing this minor the remainder vector has two zero coordinates.
Fixing its two remaining coordinates partitions the set into controlled
affine planes. Applying the slice bound to a largest part gives the count
on the whole set.
-/

@[expose] public section

namespace Odd4.Geometry

open Odd4.Recovery Finset

variable {P R : ℕ} {A : Form} {l u v : Point} {c : ℤ}
variable {S : Finset Point}

/-- One of the planes parallel to `u,v` contains a large subfamily. -/
theorem largest_plane (p : Budget P R) (hs : S.Nonempty)
    (hbox : ∀ x ∈ S, VecSize P R 1 1 x) (hu : VecSize P R 32 0 u)
    (hv : VecSize P R 32 0 v) (hind : Independent u v) :
    ∃ T : Finset Point, T ⊆ S ∧ S.card ≤ P^302 * R^2 * T.card ∧
      ∃ (w : Point) (m : ℤ) (a b : Point → ℤ), Plane P R T u v w m a b := by
  obtain ⟨i,j,hm⟩ := hind
  have hne : i ≠ j := by rintro rfl; exact hm (sub_self _)
  obtain ⟨k,t,_,_,_,_,_,hcover⟩ := other_axes hne
  let m := u i * v j - u j * v i
  let a (x : Point) := x i*v j - x j*v i
  let b (x : Point) := u i*x j - u j*x i
  let w (x : Point) := m • x - a x • u - b x • v
  have hm' : Size P R 65 0 m := ((hu i).mul (hv j)).sub ((hu j).mul (hv i)) p.two
  have ha (x : Point) (hx : x ∈ S) : Size P R 34 1 (a x) :=
    ((hbox x hx i).mul (hv j)).sub ((hbox x hx j).mul (hv i)) p.two
  have hb (x : Point) (hx : x ∈ S) : Size P R 34 1 (b x) :=
    ((hu i).mul (hbox x hx j)).sub ((hu j).mul (hbox x hx i)) p.two
  have hw (x : Point) (hx : x ∈ S) : VecSize P R 150 1 (w x) :=
    ((((hbox x hx).smul hm').sub (hu.smul (ha x hx)) p.two).sub
      (hv.smul (hb x hx)) p.two).enlarge p.one (by decide)
  have hwi (x : Point) : w x i = 0 := by
    simp only [w,m,a,b,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hwj (x : Point) : w x j = 0 := by
    simp only [w,m,a,b,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  let I := window (P^150 * R)
  have hic : (I ×ˢ I).card ≤ P^302 * R^2 := by
    rw [card_product]
    refine (Nat.mul_le_mul (p.window_bound 150) (p.window_bound 150)).trans ?_
    rw [← pow_two,mul_pow,← pow_mul,show (150+1)*2 = 302 by decide]
  let label (x : Point) := (w x k,w x t)
  obtain ⟨z,_,T,ht,htc,hlabel⟩ := select_label hs hic (fun x z => label x = z)
    (fun x hx => ⟨label x,mem_product.mpr ⟨(hw x hx k).mem_one,(hw x hx t).mem_one⟩,rfl⟩)
  obtain ⟨x₀,hx₀⟩ := nonempty_of_card_bound (card_pos.mpr hs) htc
  refine ⟨T,ht,htc,w x₀,m,a,b,hm,hm'.enlarge p.one (by decide),
    hu.enlarge p.one (by decide),hv.enlarge p.one (by decide),hw _ (ht hx₀),
    fun x hx => (ha x (ht hx)).enlarge p.one (by decide),
    fun x hx => (hb x (ht hx)).enlarge p.one (by decide),?_⟩
  intro x hx
  have he : w x = w x₀ := by
    have hz := (hlabel x hx).trans (hlabel x₀ hx₀).symm
    funext r
    rcases hcover r with rfl | rfl | rfl | rfl
    · rw [hwi,hwi]
    · rw [hwj,hwj]
    · exact congrArg Prod.fst hz
    · exact congrArg Prod.snd hz
  rw [← he]
  unfold w
  abel

namespace Equation

/-- Uniform cubic bound for every nonconstant equation. -/
theorem crude (h : Equation P R A l c S) (p : Budget P R) (hn : A ≠ 0 ∨ l ≠ 0) :
    S.card ≤ P^384 * R^3 := by
  by_cases hs : S.Nonempty
  · have hex : ∃ u : Point, VecSize P R 32 0 u ∧ u ≠ 0 ∧
        (bil A u u ≠ 0 ∨ (A = 0 ∧ lin l u ≠ 0)) := by
      by_cases ha : A = 0
      · obtain ⟨i,hi⟩ := Function.ne_iff.mp (hn.resolve_left (not_not.mpr ha))
        have hlin : lin l (unit i) ≠ 0 := by rw [lin_unit]; exact hi
        have hu : unit i ≠ 0 := by
          intro hz
          exact one_ne_zero ((unit_self i).symm.trans (congrFun hz i))
        exact ⟨unit i,(VecSize.unit P R i).enlarge p.one (by decide),hu,Or.inr ⟨ha,hlin⟩⟩
      · obtain ⟨u,hu,hq⟩ := short_nonzero p.two R h.symm ha
        have hu₀ : u ≠ 0 := by intro he; rw [he,bil_zero_left] at hq; exact hq rfl
        exact ⟨u,hu.enlarge p.one (by decide),hu₀,Or.inl hq⟩
    obtain ⟨u,hu,hu₀,hcase⟩ := hex
    obtain ⟨j,hj⟩ := exists_independent_partner hu₀
    obtain ⟨T,ht,hc,w,m,a,b,z⟩ := largest_plane p hs h.box hu
      ((VecSize.unit P R j).enlarge p.one (by decide)) hj
    have ht' : T.card ≤ P^82 * R := by
      apply (z.slice p (h.mono ht)).crude p
      rcases hcase with hq | ⟨ha,hlin⟩
      · exact Or.inl hq
      · right
        have hz (x y : Point) : bil A x y = 0 := by simp [ha,bil]
        rw [slope,hz,hz,mul_zero,zero_add]
        exact ⟨rfl,mul_ne_zero z.nonzero hlin⟩
    calc
      _ ≤ P^302 * R^2 * T.card := hc
      _ ≤ P^302 * R^2 * (P^82 * R) := Nat.mul_le_mul_left _ ht'
      _ = P^384 * R^3 := by
        rw [mul_mul_mul_comm,← pow_add,← pow_succ,show 302+82=384 by decide]
  · simp [not_nonempty_iff_eq_empty.mp hs]

theorem definite (h : Equation P R A l c S) (p : Budget P R) (hd : HasPlane P R A) :
    S.card ≤ P^305 * R^2 := by
  by_cases hs : S.Nonempty
  · obtain ⟨u,v,hu,hv,hd⟩ := hd
    obtain ⟨T,ht,hc,w,m,a,b,z⟩ := largest_plane p hs h.box hu hv (hd.independent h.symm)
    refine hc.trans ((Nat.mul_le_mul_left _ (z.definite p (h.mono ht) hd)).trans ?_)
    rw [mul_right_comm,← pow_add,show 302+3=305 by decide]
  · simp [not_nonempty_iff_eq_empty.mp hs]

theorem mixed (h : Equation P R A l c S) (p : Budget P R) (ha : A ≠ 0)
    (hv : VecSize P R 32 0 v) (hk : InKernel A v) (hl : lin l v ≠ 0) :
    S.card^2 ≤ P^689 * R^5 := by
  by_cases hs : S.Nonempty
  · obtain ⟨u,hu,hq⟩ := short_nonzero p.two R h.symm ha
    have hv₀ : v ≠ 0 := by intro he; simp [he,lin] at hl
    have hi := independent_of_bil hq hv₀ ((h.symm.swap u v).trans (hk _))
    obtain ⟨T,ht,hc,w,m,a,b,z⟩ := largest_plane p hs h.box
      (hu.enlarge p.one (by decide)) hv hi
    have hb := z.mixed p (h.mono ht) hq hk hl
    calc
      _ ≤ (P^302 * R^2 * T.card)^2 := Nat.pow_le_pow_left hc 2
      _ = (P^302 * R^2)^2 * T.card^2 := mul_pow _ _ _
      _ ≤ (P^302 * R^2)^2 * (P^85 * R) := Nat.mul_le_mul_left _ hb
      _ = P^689 * R^5 := by
        rw [mul_pow,mul_mul_mul_comm,← pow_mul,← pow_mul,← pow_add,← pow_succ,
          show 302*2+85=689 by decide]
  · simp [not_nonempty_iff_eq_empty.mp hs]

end Equation
end Odd4.Geometry
