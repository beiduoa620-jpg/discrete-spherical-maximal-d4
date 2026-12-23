module

public import Odd4.Geometry.Budget
public import Odd4.Recovery.Transform
public import Mathlib.Tactic.LinearCombination

/-!
# Integral quadratic forms and short vectors

The geometric argument works with the numerator of the recovered
quadratic. Its matrix and the complementary matrix `d I - A` have
integral entries. All changes of coordinates below use integral vectors.
-/

@[expose] public section

namespace Odd4.Geometry

open Finset Odd4.Recovery

abbrev Form := Fin 4 → Point

def lin (l x : Point) : ℤ := ∑ i, l i * x i

def bil (A : Form) (x y : Point) : ℤ := ∑ i, ∑ j, A i j * x i * y j

def unit (i : Fin 4) : Point := Pi.single i 1

def identity : Form := fun i j => if i = j then 1 else 0

def Symmetric (A : Form) : Prop := ∀ i j, A i j = A j i

/-- The integer vector `v` belongs to the kernel of the bilinear form. -/
def InKernel (A : Form) (v : Point) : Prop := ∀ x : Point, bil A v x = 0

/-- Two vectors have a nonzero coordinate minor. -/
def Independent (u v : Point) : Prop :=
  ∃ i j, u i * v j - u j * v i ≠ 0

/-- A definite binary restriction, of either sign. -/
def Definite (A : Form) (u v : Point) : Prop :=
  0 < bil A u u * bil A v v - bil A u v ^ 2

def VecSize (P R m k : ℕ) (v : Point) : Prop := ∀ i, Size P R m k (v i)

def MatSize (P R m : ℕ) (A : Form) : Prop := ∀ i j, Size P R m 0 (A i j)

variable {A : Form} {u v x y z l : Point} {i j : Fin 4} {a b : ℤ}
variable {P R m n k r : ℕ}

@[simp] lemma unit_self (i : Fin 4) : unit i i = 1 := Pi.single_eq_same i 1

lemma unit_ne (h : i ≠ j) : unit i j = 0 := Pi.single_eq_of_ne h.symm _

lemma unit_apply (i j : Fin 4) : unit i j = if j = i then 1 else 0 := by
  by_cases h : i = j
  · subst i
    simp
  · simp [unit_ne h,Ne.symm h]

lemma lin_add (l x y : Point) : lin l (x+y) = lin l x + lin l y := by
  simp [lin,mul_add,sum_add_distrib]

lemma lin_sub (l x y : Point) : lin l (x-y) = lin l x - lin l y := by
  simp [lin,mul_sub,sum_sub_distrib]

lemma lin_smul (l x : Point) (a : ℤ) : lin l (a • x) = a * lin l x := by
  simp only [lin,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

lemma lin_comm (x y : Point) : lin x y = lin y x :=
  sum_congr rfl (fun _ _ => mul_comm _ _)

lemma lin_add_left (x y z : Point) : lin (x+y) z = lin x z + lin y z := by
  simp [lin,add_mul,sum_add_distrib]

lemma lin_smul_left (x y : Point) (a : ℤ) : lin (a • x) y = a * lin x y := by
  rw [lin_comm,lin_smul,lin_comm]

@[simp] lemma lin_unit (x : Point) (i : Fin 4) : lin x (unit i) = x i := by
  simp [lin,unit_apply]

@[simp] lemma lin_self (x : Point) : lin x x = Q x := by simp [lin,Q,pow_two]

lemma bil_add_left (A : Form) (x y z : Point) :
    bil A (x+y) z = bil A x z + bil A y z := by
  simp [bil,mul_add,add_mul,sum_add_distrib]

lemma bil_add_right (A : Form) (x y z : Point) :
    bil A x (y+z) = bil A x y + bil A x z := by
  simp [bil,mul_add,sum_add_distrib]

lemma bil_sub_left (A : Form) (x y z : Point) :
    bil A (x-y) z = bil A x z - bil A y z := by
  simp [bil,mul_sub,sub_mul,sum_sub_distrib]

lemma bil_sub_right (A : Form) (x y z : Point) :
    bil A x (y-z) = bil A x y - bil A x z := by
  simp [bil,mul_sub,sum_sub_distrib]

lemma bil_smul_left (A : Form) (x y : Point) (a : ℤ) :
    bil A (a • x) y = a * bil A x y := by
  simp only [bil,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

lemma bil_smul_right (A : Form) (x y : Point) (a : ℤ) :
    bil A x (a • y) = a * bil A x y := by
  simp only [bil,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

@[simp] lemma bil_zero_left (A : Form) (x : Point) : bil A 0 x = 0 := by simp [bil]

@[simp] lemma bil_zero_right (A : Form) (x : Point) : bil A x 0 = 0 := by simp [bil]

lemma Symmetric.swap (h : Symmetric A) (x y : Point) : bil A x y = bil A y x := by
  unfold bil
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  rw [h j i]
  ring

@[simp] lemma bil_units (A : Form) (i j : Fin 4) :
    bil A (unit i) (unit j) = A i j := by
  simp [bil,unit_apply]

@[simp] lemma bil_identity (x y : Point) : bil identity x y = lin x y := by
  simp [identity,bil,lin,ite_mul]

lemma symmetric_identity : Symmetric identity := by
  intro i j
  simp [identity,eq_comm]

lemma quad_eq (A : Form) (l : Point) (c : ℤ) (x : Point) :
    quad A l c x = bil A x x + lin l x + c := rfl

lemma bil_from_units (A : Form) (x y : Point) :
    bil A x y = ∑ i, bil A x (unit i) * y i := by
  unfold bil
  simp only [unit_apply,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true,sum_mul]
  exact sum_comm

lemma kernel_of_units (h : ∀ i, bil A v (unit i) = 0) : InKernel A v := by
  intro x
  rw [bil_from_units]
  simp [h]

lemma Q_pos (hx : x ≠ 0) : 0 < Q x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi) (sq_le_Q x i)

lemma Independent.left_ne (h : Independent u v) : u ≠ 0 := by
  rintro rfl
  obtain ⟨i,j,h⟩ := h
  simp at h

lemma Independent.right_ne (h : Independent u v) : v ≠ 0 := by
  rintro rfl
  obtain ⟨i,j,h⟩ := h
  simp at h

lemma Independent.relation (h : Independent u v) (he : a • u + b • v = (0 : Point)) :
    a = 0 ∧ b = 0 := by
  obtain ⟨i,j,hij⟩ := h
  have hi := congrFun he i
  have hj := congrFun he j
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hi hj
  constructor <;> apply mul_left_cancel₀ hij
  · linear_combination v j * hi - v i * hj
  · linear_combination u i * hj - u j * hi

lemma independent_of_relation
    (h : ∀ a b : ℤ, a • u + b • v = (0 : Point) → a = 0 ∧ b = 0) :
    Independent u v := by
  have hu : u ≠ 0 := by
    intro hu
    exact one_ne_zero (h 1 0 (by simp [hu])).1
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  by_contra hn
  have hz : ∀ j, u i * v j - u j * v i = 0 :=
    fun j => of_not_not (fun hj => hn ⟨i,j,hj⟩)
  have he : (-(v i)) • u + u i • v = (0 : Point) := by
    funext j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    linear_combination hz j
  exact hi (h _ _ he).2

lemma Independent.gram (h : Independent u v) :
    0 < Q u * Q v - lin u v ^ 2 := by
  have hu := Q_pos h.left_ne
  have hz : (-(lin u v)) • u + Q u • v ≠ (0 : Point) := by
    intro he
    exact hu.ne' (h.relation he).2
  have hpos := Q_pos hz
  rw [← lin_self] at hpos
  simp only [lin_add,lin_smul,lin_add_left,lin_smul_left] at hpos
  simp only [lin_self,lin_comm v u] at hpos
  apply pos_of_mul_pos_right _ hu.le
  convert hpos using 1
  ring

lemma Independent.identity_definite (h : Independent u v) : Definite identity u v := by
  simpa only [Definite,bil_identity,lin_self] using h.gram

lemma VecSize.unit (P R : ℕ) (i : Fin 4) : VecSize P R 0 0 (unit i) := by
  intro j
  simp only [unit_apply,Size,pow_zero,mul_one]
  split <;> simp

lemma VecSize.enlarge (h : VecSize P R m k u) (hp : 1 ≤ P) (hm : m ≤ n) :
    VecSize P R n k u := fun i => (h i).enlarge hp hm

lemma VecSize.add (h : VecSize P R m k u) (h' : VecSize P R n k v) (hp : 2 ≤ P) :
    VecSize P R (max m n + 1) k (u+v) := fun i => (h i).add (h' i) hp

lemma VecSize.sub (h : VecSize P R m k u) (h' : VecSize P R n k v) (hp : 2 ≤ P) :
    VecSize P R (max m n + 1) k (u-v) := fun i => (h i).sub (h' i) hp

lemma VecSize.smul (h : VecSize P R m k u) (ha : Size P R n r a) :
    VecSize P R (n+m) (r+k) (a • u) := fun i => ha.mul (h i)

lemma VecSize.lin_size (hu : VecSize P R m k u) (hv : VecSize P R n r v)
    (hp : 4 ≤ P) : Size P R (m+n+1) (k+r) (lin u v) :=
  Size.sum_four hp _ (fun i => (hu i).mul (hv i))

lemma MatSize.bil_size {d : ℕ} (h : MatSize P R d A) (hu : VecSize P R m k u)
    (hv : VecSize P R n r v) (hp : 4 ≤ P) : Size P R (d+m+n+2) (k+r) (bil A u v) := by
  unfold bil
  apply Size.sum_four hp
  intro i
  apply Size.sum_four hp
  intro j
  simpa only [Nat.zero_add] using ((h i j).mul (hu i)).mul (hv j)

lemma size_of_cube (hp : 4 ≤ P) (hx : x ∈ cube (4*R)) : VecSize P R 1 1 x := by
  intro i
  have hxi := abs_le.mpr (mem_cube.mp hx i)
  exact Size.of_window (mem_window.mpr hxi) (by simpa using Nat.mul_le_mul_right R hp)

lemma eq_zero_of_minor (h : u i * v j - u j * v i ≠ 0)
    (hi : a*u i + b*v i = 0) (hj : a*u j + b*v j = 0) : a = 0 ∧ b = 0 := by
  constructor <;> apply mul_left_cancel₀ h
  · linear_combination v j * hi - v i * hj
  · linear_combination u i * hj - u j * hi

lemma other_axes {i j : Fin 4} (h : i ≠ j) :
    ∃ k l : Fin 4, k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ l ≠ k ∧
      ∀ t : Fin 4, t = i ∨ t = j ∨ t = k ∨ t = l := by
  revert i j
  decide

lemma independent_of_bil {A : Form} (hu : bil A u u ≠ 0)
    (hv : v ≠ 0) (horth : bil A u v = 0) : Independent u v := by
  apply independent_of_relation
  intro a b he
  have h := congrArg (bil A u) he
  rw [bil_add_right,bil_smul_right,bil_smul_right,horth,bil_zero_right,mul_zero,add_zero] at h
  have ha := (mul_eq_zero.mp h).resolve_right hu
  subst a
  rw [zero_smul,zero_add] at he
  exact ⟨rfl,(smul_eq_zero.mp he).resolve_right hv⟩

lemma Definite.first (h : Definite A u v) : bil A u u ≠ 0 := by
  unfold Definite at h
  intro he
  rw [he,zero_mul] at h
  exact (sq_nonneg _).not_gt (sub_pos.mp h)

lemma Definite.independent (h : Definite A u v) (hs : Symmetric A) :
    Independent u v := by
  apply independent_of_relation
  intro a b he
  have hu := congrArg (bil A u) he
  have hv := congrArg (bil A v) he
  rw [bil_add_right,bil_smul_right,bil_smul_right,bil_zero_right] at hu
  rw [bil_add_right,bil_smul_right,bil_smul_right,bil_zero_right,hs.swap v u] at hv
  unfold Definite at h
  constructor <;> apply mul_left_cancel₀ h.ne'
  · linear_combination bil A v v * hu - bil A u v * hv
  · linear_combination bil A u u * hv - bil A u v * hu

end Odd4.Geometry
