module

public import Odd4.Geometry.Circle
public import Odd4.Geometry.Counts

/-!
# Complementary quadratic equations for inputs and centers

The chosen squared radius satisfies `d*n(x) = quad A l c x`.
For a prescribed input `y`, incidence becomes a quadratic equation
with matrix `d I - A` and linear coefficient `-(2 d y + l)`.
On the kernel of that matrix the original form is `d` times the
Euclidean form.
-/

@[expose] public section

namespace Odd4.Geometry

open Odd4.Recovery Finset

def centers (E : Finset Point) (n : Point → ℕ) (y : Point) : Finset Point :=
  E.filter fun x => Q (x-y) = (n x : ℤ)

def level (Y : Finset Point) (A : Form) (l : Point) (c s : ℤ) : Finset Point :=
  Y.filter fun y => quad A l c y = s

def complement (d : ℤ) (A : Form) : Form := fun i j => d * identity i j - A i j

def normal (d : ℤ) (l y : Point) : Point := (2*d) • y + l

structure Choice (P R : ℕ) (E : Finset Point) (n : Point → ℕ)
    (A : Form) (l : Point) (c d : ℤ) : Prop where
  budget : Budget P R
  box : E ⊆ cube R
  den : 0 < d
  den_le : d ≤ (P : ℤ)
  symm : Symmetric A
  matrix : MatSize P R 1 A
  linear : VecSize P R 1 1 l
  fit : ∀ x ∈ E, d * (n x : ℤ) = quad A l c x
  nonconstant : A ≠ 0 ∨ l ≠ 0

variable {P R : ℕ} {E Y : Finset Point} {n : Point → ℕ}
variable {A : Form} {u v x y : Point} {l : Point} {c d : ℤ}

@[simp] lemma mem_centers : x ∈ centers E n y ↔ x ∈ E ∧ Q (x-y) = (n x : ℤ) := by
  simp [centers]

lemma complement_bil (d : ℤ) (A : Form) (x y : Point) :
    bil (complement d A) x y = d * lin x y - bil A x y := by
  rw [← bil_identity]
  simp only [complement,bil,sub_mul,sum_sub_distrib,Finset.mul_sum,mul_assoc]

lemma normal_lin (d : ℤ) (l y x : Point) :
    lin (normal d l y) x = 2*d * lin y x + lin l x := by
  rw [normal,lin_add_left,lin_smul_left]

lemma lin_neg_left (u v : Point) : lin (-u) v = -lin u v := by
  simp [lin,neg_mul,sum_neg_distrib]

namespace Choice

variable (h : Choice P R E n A l c d)
include h

lemma center_size {x : Point} (hx : x ∈ E) : VecSize P R 1 1 x := by
  intro i
  have hxi := abs_le.mpr (mem_cube.mp (h.box hx) i)
  exact Size.of_window (mem_window.mpr hxi) (by simpa using Nat.le_mul_of_pos_left R h.budget.pos)

lemma normal_injective : Function.Injective (normal d l) := by
  intro y z he
  exact (smul_right_inj (mul_ne_zero (by decide : (2 : ℤ) ≠ 0) h.den.ne')).mp
    (add_right_cancel he)

lemma normal_size (hy : VecSize P R 1 1 y) : VecSize P R 3 1 (normal d l y) := by
  have hp := h.budget
  have hd : Size P R 1 0 d := by simpa [Size,abs_of_pos h.den] using h.den_le
  intro i
  have hm : Size P R 2 1 (d * y i) := hd.mul (hy i)
  have hl := (h.linear i).enlarge hp.one (by decide : 1 ≤ 2)
  change |2*d*y i + l i| ≤ _
  calc
    _ ≤ |2*d*y i| + |l i| := abs_add_le _ _
    _ ≤ 3 * ((P : ℤ)^2 * R) := by
      rw [mul_assoc,abs_mul,abs_of_pos (by decide : (0 : ℤ) < 2)]
      linarith only [hm.abs_le_one,hl.abs_le_one]
    _ ≤ (P : ℤ) * ((P : ℤ)^2 * R) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show 3 ≤ P from le_trans (by decide) hp.four)) (by positivity)
    _ = _ := by ring

lemma complement_symm : Symmetric (complement d A) := by
  intro i j
  rw [complement,complement,symmetric_identity i j,h.symm i j]

lemma complement_size : MatSize P R 2 (complement d A) := by
  intro i j
  have hid : Size P R 1 0 (d*identity i j) := by
    unfold identity
    split
    · simpa [Size,abs_of_pos h.den] using h.den_le
    · rw [mul_zero]; exact Size.of_zero _ _ _ _
  exact hid.sub (h.matrix _ _) h.budget.two

lemma center_identity (hx : x ∈ centers E n y) :
    bil (complement d A) x x - lin (normal d l y) x + (d * Q y-c) = 0 := by
  obtain ⟨hx,hs⟩ := mem_centers.mp hx
  have he := h.fit _ hx
  rw [quad_eq,← hs,Q_sub] at he
  rw [complement_bil,lin_self,normal_lin,lin_comm y x]
  linear_combination he

lemma center_equation (hy : VecSize P R 1 1 y) :
    Equation P R (complement d A) (-(normal d l y)) (d * Q y-c) (centers E n y) := by
  refine ⟨h.complement_symm,h.complement_size,fun i => (h.normal_size hy i).neg,
    fun x hx => h.center_size (mem_centers.mp hx).1,?_⟩
  intro x hx
  rw [quad_eq,lin_neg_left,← sub_eq_add_neg]
  exact h.center_identity hx

lemma level_equation (hy : ∀ y ∈ Y, VecSize P R 1 1 y) (s : ℤ) :
    Equation P R A l (c-s) (level Y A l c s) := by
  refine ⟨h.symm,fun i j => (h.matrix i j).enlarge h.budget.one (by decide),
    h.linear.enlarge h.budget.one (by decide),fun y h' => hy _ (mem_filter.mp h').1,?_⟩
  intro y h'
  have he := (mem_filter.mp h').2
  rw [quad_eq] at he ⊢
  linear_combination he

lemma plane_of_kernel (hk : HasKernelPair P R (complement d A)) : HasPlane P R A := by
  obtain ⟨u,v,hu,hv,hi,hku,hkv⟩ := hk
  have he (u : Point) (hu : InKernel (complement d A) u) (z : Point) :
      bil A u z = d * lin u z := by
    have he := hu z
    rw [complement_bil] at he
    exact (sub_eq_zero.mp he).symm
  refine ⟨u,v,hu,hv,?_⟩
  rw [Definite,he _ hku,he _ hkv,he _ hku,lin_self,lin_self]
  have hpos := mul_pos (sq_pos_of_ne_zero h.den.ne') hi.gram
  convert hpos using 1
  ring

lemma plane_of_zero (hz : complement d A = 0) : HasPlane P R A := by
  apply h.plane_of_kernel
  have hk (z : Point) : InKernel (complement d A) z := by
    intro x
    simp [hz,bil]
  refine ⟨unit 0,unit 1,(VecSize.unit P R _).enlarge h.budget.one (by decide),
    (VecSize.unit P R _).enlarge h.budget.one (by decide),?_,hk _,hk _⟩
  exact ⟨0,1,by simp [unit_apply]⟩

end Choice
end Odd4.Geometry
