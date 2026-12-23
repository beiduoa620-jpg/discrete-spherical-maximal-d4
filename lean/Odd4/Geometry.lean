module

public import Odd4.Geometry.Estimate
public import Odd4.Geometry.Statement

/-!
# Geometry of nonconstant quadratic pieces

The low threshold uses the cubic count for polynomial levels and the
definite-plane bound for the number of centers. The high threshold uses
the definite-plane count for levels, and combines a pointwise estimate
with an exceptional second moment for the number of centers.
-/

@[expose] public section

namespace Odd4.Geometry

open Odd4.Recovery Odd4.Large Finset

variable {R : ℕ} {E : Finset Point} {n : Point → ℕ}

/-- Interchange the sum over centers and the sum over inputs in their
selected spheres. Every such input belongs to the enlarged box. -/
theorem sphere_sum (hx : ∀ x ∈ E, InBox R x) (hn : ∀ x ∈ E, n x ≤ 4 * R^2)
    (g : Point → ℝ) :
    (∑ x ∈ E, ∑ v ∈ sphere (n x), g (x-v)) =
      ∑ y ∈ pad R, ((centers E n y).card : ℝ) * g y := by
  calc
    _ = ∑ x ∈ E, ∑ y ∈ pad R, if Q (x-y) = (n x : ℤ) then g y else 0 := by
      refine sum_congr rfl (fun x hx' => ?_)
      rw [← sum_filter]
      apply sum_bij (fun v _ => x-v)
      · intro v hv
        exact mem_filter.mpr ⟨sphere_input (hx _ hx') (hn _ hx') hv,
          by rw [sub_sub_cancel,mem_sphere.mp hv]⟩
      · intro u _ v _ h
        exact sub_right_inj.mp h
      · intro y hy
        exact ⟨x-y,mem_sphere.mpr (mem_filter.mp hy).2,sub_sub_cancel _ _⟩
      · intro v _
        rfl
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl (fun y _ => ?_)
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      rfl

/-- Geometric estimates for a nonconstant polynomial piece, with no
lower bound on the nonzero coefficients beyond integrality. -/
theorem geometry : Statement := by
  obtain ⟨R₀,hbudget⟩ := exists_budget
  refine ⟨budgetExponent,R₀,?_⟩
  intro R B hR _ hBR E n hx hn A l c d hd hdb hs hA hl _ he hnc
  obtain ⟨P,hbp,p⟩ := hbudget R B hR hBR
  have hchoice : Choice P R E n A l c d := by
    refine ⟨p,?_,by exact_mod_cast hd,by exact_mod_cast hdb.trans hbp,hs,?_,?_,he,hnc⟩
    · intro x hx'
      apply mem_cube.mpr
      intro i
      have := hx x hx' i
      omega
    · intro i j
      simpa [Size] using (hA i j).trans (show (B : ℤ) ≤ P by exact_mod_cast hbp)
    · intro i
      have hi := (hl i).trans (mul_le_mul_of_nonneg_left
        (show (B : ℤ) ≤ P by exact_mod_cast hbp) (Int.natCast_nonneg R))
      simpa [Size,mul_comm] using hi
  have hy (y : Point) (hy : y ∈ pad R) : VecSize P R 1 1 y :=
    size_of_cube p.four (pad_cube R hy)
  have hn' : ∀ x ∈ E, n x ≤ 4 * R^2 := fun x hx' => (hn x hx').2
  rcases hchoice.alternatives hy with ⟨hlevel,hcount⟩ | ⟨hlevel,hcount⟩
  · refine ⟨1/4, Or.inr rfl, ?_, ?_⟩
    · intro s
      exact p.real_bound (k := 384) (j := 3) (by decide) (by norm_num) (hlevel s)
    · refine ⟨0,?_⟩
      intro g M hM hg _ _ h₁
      rw [sphere_sum hx hn' g]
      exact low_estimate p hcount g M hM hg h₁
  · refine ⟨9/10, Or.inl rfl, ?_, ?_⟩
    · intro s
      exact p.real_bound (k := 305) (j := 2) (by decide) (by norm_num) (hlevel s)
    · obtain ⟨z,hz⟩ := high_estimate p hcount
      refine ⟨z,?_⟩
      intro g M hM hg hg₀ h₂ h₁
      rw [sphere_sum hx hn' g]
      exact hz g M hM hg hg₀ h₂ h₁

end Odd4.Geometry
