module

public import Odd4.Geometry.Plane

/-!
# Sphere sections with two prescribed linear coordinates

The exceptional inputs in the mixed incidence bound satisfy two affine
constraints with short independent normals. Solving those two equations
by one nonzero minor supplies an integral affine-plane parametrization.
The Euclidean form is definite on that plane.
-/

@[expose] public section

namespace Odd4.Geometry

open Finset Odd4.Recovery

variable {P R : ℕ} {S : Finset Point} {u v x : Point} {n : ℕ}

private lemma lin_four {i j k l : Fin 4} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hli : l ≠ i) (hlj : l ≠ j) (hlk : l ≠ k)
    (hc : ∀ t : Fin 4, t = i ∨ t = j ∨ t = k ∨ t = l) (u y : Point) :
    lin u y = u i*y i + u j*y j + u k*y k + u l*y l := by
  have hy : y = y i • unit i + y j • unit j + y k • unit k + y l • unit l := by
    funext t
    rcases hc t with rfl | rfl | rfl | rfl <;>
      simp [unit_apply,hij,hij.symm,hki,hki.symm,hkj,hkj.symm,hli,hli.symm,
        hlj,hlj.symm,hlk,hlk.symm]
  conv_lhs => rw [hy]
  simp only [lin_add,lin_smul,lin_unit]
  ring

private lemma affine_constraints (p : Budget P R) (hne : S.Nonempty)
    (hbox : ∀ y ∈ S, VecSize P R 1 1 y) (hu : VecSize P R 32 0 u)
    (hv : VecSize P R 32 0 v) (hind : Independent u v)
    (hconst : ∀ y ∈ S, ∀ z ∈ S, lin u y = lin u z ∧ lin v y = lin v z) :
    ∃ (U V w : Point) (m : ℤ) (a b : Point → ℤ),
      Plane P R S U V w m a b ∧ Independent U V := by
  obtain ⟨i,j,hij⟩ := hind
  have hij' : i ≠ j := by rintro rfl; exact hij (sub_self _)
  obtain ⟨k,l,hki,hkj,hli,hlj,hlk,hcover⟩ := other_axes hij'
  obtain ⟨z,hz⟩ := hne
  let m := u i*v j - u j*v i
  let U (t : Fin 4) : Point := m • unit t - (v j*u t-u j*v t) • unit i -
    (u i*v t-v i*u t) • unit j
  let w : Point := (v j*lin u z-u j*lin v z) • unit i + (u i*lin v z-v i*lin u z) • unit j
  have hm : Size P R 65 0 m := ((hu i).mul (hv j)).sub ((hu j).mul (hv i)) p.two
  have hU (t : Fin 4) : VecSize P R 70 0 (U t) := by
    have ha := ((hv j).mul (hu t)).sub ((hu j).mul (hv t)) p.two
    have hb := ((hu i).mul (hv t)).sub ((hv i).mul (hu t)) p.two
    exact ((((VecSize.unit P R t).smul hm).sub ((VecSize.unit P R i).smul ha) p.two).sub
      ((VecSize.unit P R j).smul hb) p.two).enlarge p.one (by decide)
  have hw : VecSize P R 150 1 w := by
    have ha := hu.lin_size (hbox _ hz) p.four
    have hb := hv.lin_size (hbox _ hz) p.four
    have hc := ((hv j).mul ha).sub ((hu j).mul hb) p.two
    have hd := ((hu i).mul hb).sub ((hv i).mul ha) p.two
    exact (((VecSize.unit P R i).smul hc).add ((VecSize.unit P R j).smul hd)
      p.two).enlarge p.one (by decide)
  refine ⟨U k,U l,w,m,(fun y => y k),(fun y => y l),⟨hij,hm.enlarge p.one (by decide),
    hU k,hU l,hw,fun y hy => (hbox y hy k).enlarge p.one (by decide),
    fun y hy => (hbox y hy l).enlarge p.one (by decide),?_⟩,?_⟩
  · intro y hy
    obtain ⟨hu',hv'⟩ := hconst y hy z hz
    unfold w
    rw [← hu',← hv',lin_four hij' hki hkj hli hlj hlk hcover,
      lin_four hij' hki hkj hli hlj hlk hcover]
    funext t
    rcases hcover t with rfl | rfl | rfl | rfl <;>
      simp [U,m,unit_apply,hij',hij'.symm,hki,hki.symm,hkj,hkj.symm,hli,hli.symm,
        hlj,hlj.symm,hlk,hlk.symm] <;> ring
  · refine ⟨k,l,?_⟩
    have hm' : m ≠ 0 := hij
    simp [U,unit_apply,hki,hkj,hli,hlj,hlk,hlk.symm,hm']

lemma identity_size (p : Budget P R) : MatSize P R 2 identity := by
  intro i j
  unfold identity
  split
  · exact Size.enlarge (show Size P R 0 0 1 by simp [Size]) p.one (by decide)
  · exact Size.of_zero _ _ _ _

lemma Q_sub (x y : Point) : Q (x-y) = Q x - 2*lin x y + Q y := by
  rw [← lin_self,lin_sub,lin_comm _ x,lin_sub,lin_comm (x-y),lin_sub,
    lin_self,lin_self,lin_comm y x]
  ring

/-- An arbitrary lattice sphere has few points in a plane defined by
two independent short normals. -/
theorem circle_count (p : Budget P R) (hx : VecSize P R 1 1 x)
    (hbox : ∀ y ∈ S, VecSize P R 1 1 y) (hu : VecSize P R 32 0 u)
    (hv : VecSize P R 32 0 v) (hind : Independent u v)
    (hconst : ∀ y ∈ S, ∀ z ∈ S, lin u y = lin u z ∧ lin v y = lin v z)
    (hQ : ∀ y ∈ S, Q (x-y) = (n : ℤ)) : S.card ≤ P^3 := by
  by_cases hne : S.Nonempty
  · obtain ⟨U,V,w,m,a,b,z,hi⟩ := affine_constraints p hne hbox hu hv hind hconst
    have h₂ : Size P R 1 0 (-2) := by
      simpa [Size] using (show (2 : ℤ) ≤ P by exact_mod_cast p.two)
    have heq : Equation P R identity ((-2 : ℤ) • x) (Q x - n) S := by
      refine ⟨symmetric_identity,identity_size p,(hx.smul h₂).enlarge p.one (by decide),
        hbox,?_⟩
      intro y hy
      rw [quad_eq,bil_identity,lin_self,lin_smul_left]
      have h := hQ y hy
      rw [Q_sub] at h
      linear_combination h
    exact z.definite p heq hi.identity_definite
  · simp [not_nonempty_iff_eq_empty.mp hne]

end Odd4.Geometry
