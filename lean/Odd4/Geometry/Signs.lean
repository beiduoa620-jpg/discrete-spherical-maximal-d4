module

public import Odd4.Geometry.Forms

/-!
# Finding a short definite plane or two short kernel vectors

For any nonzero symmetric integral form a coordinate vector or a sum of
two coordinate vectors has nonzero quadratic value. Project away that
vector by clearing the denominator in the orthogonal projection. Repeat
once if the projected form is nonzero. Among three mutually orthogonal
vectors of nonzero quadratic value two have the same sign. If the process
stops earlier, the last projected vectors lie in the kernel.
-/

@[expose] public section

namespace Odd4.Geometry

open Odd4.Recovery

variable {P R : ℕ} {A : Form} {u v x : Point}

/-- A plane on which the restriction is definite, with a quantitative
height bound on a spanning pair. -/
def HasPlane (P R : ℕ) (A : Form) : Prop :=
  ∃ u v : Point, VecSize P R 32 0 u ∧ VecSize P R 32 0 v ∧ Definite A u v

def HasKernelPair (P R : ℕ) (A : Form) : Prop :=
  ∃ u v : Point, VecSize P R 32 0 u ∧ VecSize P R 32 0 v ∧
    Independent u v ∧ InKernel A u ∧ InKernel A v

theorem short_nonzero (hP : 2 ≤ P) (R : ℕ) (hs : Symmetric A) (ha : A ≠ 0) :
    ∃ u : Point, VecSize P R 1 0 u ∧ bil A u u ≠ 0 := by
  by_contra hn
  have hz (u : Point) (hu : VecSize P R 1 0 u) : bil A u u = 0 :=
    of_not_not fun h => hn ⟨u,hu,h⟩
  apply ha
  funext i j
  have hi := VecSize.unit P R i
  have hj := VecSize.unit P R j
  have hii := hz _ (hi.enlarge (by omega) (by decide : 0 ≤ 1))
  have hjj := hz _ (hj.enlarge (by omega) (by decide : 0 ≤ 1))
  have hij := hz _ (hi.add hj hP)
  rw [bil_add_left,bil_add_right,bil_add_right,hii,hjj,hs.swap (unit j) (unit i),
    bil_units] at hij
  change A i j = 0
  omega

/-- Clear the denominator `bil A v v` in the orthogonal projection. -/
def away (A : Form) (v x : Point) : Point :=
  bil A v v • x - bil A v x • v

lemma away_add (A : Form) (v x y : Point) : away A v (x+y) = away A v x + away A v y := by
  unfold away
  rw [bil_add_right,smul_add,add_smul]
  abel

lemma away_orth (A : Form) (v x : Point) : bil A v (away A v x) = 0 := by
  rw [away,bil_sub_right,bil_smul_right,bil_smul_right]
  ring

lemma away_pair {u v : Point} (h : bil A u v = 0) (x : Point) :
    bil A u (away A v x) = bil A v v * bil A u x := by
  rw [away,bil_sub_right,bil_smul_right,bil_smul_right,h,mul_zero,sub_zero]

/-- Vanishing of the projected quadratic form on coordinate vectors and
their pairwise sums forces all projected coordinate vectors into the kernel. -/
private lemma kernel_of_projected_zero (hP : 2 ≤ P) (hs : Symmetric A)
    (F : Point → Point) (hadd : ∀ x y, F (x+y) = F x + F y)
    {M : ℤ} (hm : M ≠ 0)
    (hproj : ∀ x y, bil A (F x) (F y) = M * bil A (F x) y)
    (hzero : ∀ x, VecSize P R 1 0 x → bil A (F x) (F x) = 0) :
    ∀ i, InKernel A (F (unit i)) := by
  intro i
  apply kernel_of_units
  intro j
  have hi := VecSize.unit P R i
  have hj := VecSize.unit P R j
  have hii := hzero _ (hi.enlarge (by omega) (by decide : 0 ≤ 1))
  have hjj := hzero _ (hj.enlarge (by omega) (by decide : 0 ≤ 1))
  have hij := hzero _ (hi.add hj hP)
  rw [hadd,bil_add_left,bil_add_right,bil_add_right,hii,hjj,hs.swap (F (unit j)) (F (unit i))]
    at hij
  apply mul_left_cancel₀ hm
  rw [← hproj,mul_zero]
  omega

lemma exists_independent_partner (hu : u ≠ 0) : ∃ j, Independent u (unit j) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  obtain ⟨j,hj⟩ := exists_ne i
  refine ⟨j,i,j,?_⟩
  simpa only [unit_self,unit_ne hj,mul_zero,mul_one,sub_zero] using! hi

/-- A nonzero multiple of the identity, modified by two rank-one
operators, has two linearly independent columns. -/
private lemma independent_columns (h : Independent u v)
    (F : Point → Point) {M : ℤ} (hm : M ≠ 0)
    (hrep : ∀ i, ∃ a b : ℤ, F (unit i) = M • unit i - a • u - b • v) :
    ∃ k l, Independent (F (unit k)) (F (unit l)) := by
  obtain ⟨i,j,hij⟩ := h
  have hne : i ≠ j := by rintro rfl; exact hij (sub_self _)
  obtain ⟨k,l,hki,hkj,hli,hlj,hlk,_⟩ := other_axes hne
  obtain ⟨a,b,hk⟩ := hrep k
  obtain ⟨c,d,hl⟩ := hrep l
  refine ⟨k,l,independent_of_relation ?_⟩
  intro s t hst
  rw [hk,hl] at hst
  have hcoord (r : Fin 4) :
      (s*a + t*c)*u r + (s*b + t*d)*v r = M*(s*unit k r + t*unit l r) := by
    have he := congrFun hst r
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he
    linear_combination -he
  have hi := hcoord i
  have hj := hcoord j
  rw [unit_ne hki,unit_ne hli,mul_zero,mul_zero,zero_add,mul_zero] at hi
  rw [unit_ne hkj,unit_ne hlj,mul_zero,mul_zero,zero_add,mul_zero] at hj
  obtain ⟨ha,hb⟩ := eq_zero_of_minor hij hi hj
  have h₁ := hcoord k
  have h₂ := hcoord l
  simp only [ha,hb,unit_self,unit_ne hlk,unit_ne hlk.symm,zero_mul,mul_one,
    mul_zero,add_zero,zero_add] at h₁ h₂
  exact ⟨(mul_eq_zero.mp h₁.symm).resolve_left hm,
    (mul_eq_zero.mp h₂.symm).resolve_left hm⟩

private lemma definite_of_sign {u v : Point} (h : bil A u v = 0)
    (hp : 0 < bil A u u * bil A v v) : Definite A u v := by
  simpa [Definite,h] using hp

private lemma two_matching_signs {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    0 < a*b ∨ 0 < a*c ∨ 0 < b*c := by
  simp only [mul_pos_iff]
  omega

/-- A nonzero symmetric form either has a short definite restriction or
has a pair of independent short kernel vectors. -/
theorem plane_or_kernel (hP : 4 ≤ P) (hs : Symmetric A) (ha : A ≠ 0)
    (hb : MatSize P R 2 A) : HasPlane P R A ∨ HasKernelPair P R A := by
  have hp : 2 ≤ P := by omega
  have hp₁ : 1 ≤ P := by omega
  obtain ⟨u,hu,hq⟩ := short_nonzero hp R hs ha
  have h₁ (z : Point) (hz : VecSize P R 1 0 z) :
      VecSize P R 8 0 (away A u z) :=
    (hz.smul (hb.bil_size hu hu hP)).sub (hu.smul (hb.bil_size hu hz hP)) hp
  by_cases hn : ∃ z, VecSize P R 1 0 z ∧ bil A (away A u z) (away A u z) ≠ 0
  · obtain ⟨z,hz,hzq⟩ := hn
    let v := away A u z
    have hv : VecSize P R 8 0 v := h₁ z hz
    have hvq : bil A v v ≠ 0 := hzq
    have huv : bil A u v = 0 := away_orth _ _ _
    have hind := independent_of_bil hq (show v ≠ 0 by
      intro h; rw [h,bil_zero_left] at hvq; exact hvq rfl) huv
    let F := fun w => away A v (away A u w)
    have h₂ (w : Point) (hw : VecSize P R 1 0 w) : VecSize P R 29 0 (F w) :=
      ((h₁ _ hw).smul (hb.bil_size hv hv hP)).sub
        (hv.smul (hb.bil_size hv (h₁ _ hw) hP)) hp
    have hFu (w : Point) : bil A u (F w) = 0 := by
      unfold F
      rw [away_pair huv,away_orth,mul_zero]
    have hFv (w : Point) : bil A v (F w) = 0 := away_orth _ _ _
    by_cases ht : ∃ w, VecSize P R 1 0 w ∧ bil A (F w) (F w) ≠ 0
    · obtain ⟨w,hw,hwq⟩ := ht
      have hu' := hu.enlarge hp₁ (by decide : 1 ≤ 32)
      have hv' := hv.enlarge hp₁ (by decide : 8 ≤ 32)
      have hw' := (h₂ _ hw).enlarge hp₁ (by decide : 29 ≤ 32)
      left
      rcases two_matching_signs hq hvq hwq with h | h | h
      · exact ⟨u,v,hu',hv',definite_of_sign huv h⟩
      · exact ⟨u,F w,hu',hw',definite_of_sign (hFu w) h⟩
      · exact ⟨v,F w,hv',hw',definite_of_sign (hFv w) h⟩
    · right
      have hm := mul_ne_zero hvq hq
      have hadd (x y : Point) : F (x+y) = F x + F y := by
        simp only [F,away_add]
      have hproj (x y : Point) :
          bil A (F x) (F y) = (bil A v v * bil A u u) * bil A (F x) y := by
        have hxu := (hs.swap (F x) u).trans (hFu x)
        have hxv := (hs.swap (F x) v).trans (hFv x)
        change bil A (F x) (away A v (away A u y)) = _
        rw [away_pair hxv,away_pair hxu,mul_assoc]
      have hker := kernel_of_projected_zero (R := R) hp hs F hadd hm hproj
        (fun x hx => of_not_not fun h => ht ⟨x,hx,h⟩)
      have hrep (i : Fin 4) :
          ∃ a b : ℤ, F (unit i) = (bil A v v * bil A u u) • unit i - a • u - b • v := by
        refine ⟨bil A v v * bil A u (unit i),bil A v (away A u (unit i)),?_⟩
        simp only [F,away,smul_sub,smul_smul]
      obtain ⟨i,j,hij⟩ := independent_columns hind F hm hrep
      have hvec (t : Fin 4) : VecSize P R 32 0 (F (unit t)) :=
        (h₂ _ ((VecSize.unit P R t).enlarge hp₁ (by decide))).enlarge hp₁ (by decide)
      exact ⟨_,_,hvec i,hvec j,hij,hker i,hker j⟩
  · right
    have hproj (x y : Point) :
        bil A (away A u x) (away A u y) = bil A u u * bil A (away A u x) y :=
      away_pair ((hs.swap _ _).trans (away_orth _ _ _)) _
    have hker := kernel_of_projected_zero (R := R) hp hs (away A u) (away_add A u) hq hproj
      (fun x hx => of_not_not fun h => hn ⟨x,hx,h⟩)
    obtain ⟨r,hr⟩ := exists_independent_partner (show u ≠ 0 by
      intro h; rw [h,bil_zero_left] at hq; exact hq rfl)
    have hrep (i : Fin 4) :
        ∃ a b : ℤ, away A u (unit i) = bil A u u • unit i - a • u - b • unit r :=
      ⟨bil A u (unit i),0,by rw [zero_smul,sub_zero]; rfl⟩
    obtain ⟨i,j,hij⟩ := independent_columns hr _ hq hrep
    have hvec (t : Fin 4) : VecSize P R 32 0 (away A u (unit t)) :=
      (h₁ _ ((VecSize.unit P R t).enlarge hp₁ (by decide))).enlarge hp₁ (by decide)
    exact ⟨_,_,hvec i,hvec j,hij,hker i,hker j⟩

end Odd4.Geometry
