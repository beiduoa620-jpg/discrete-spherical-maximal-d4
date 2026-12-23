module

public import Odd4.Answer

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Question

/-!
# The dual question

For a finite set E of centres with a choice of squared radii, K is
the sum of the translated probability measures. The two implications
below use only the indicated hypothesis. We prove the distribution
estimate for sums over E by deleting a point of minimum value.
-/

open Odd4.Assembly

variable {E : Finset Lattice} {n : Lattice → ℕ}

/-- A finite set containing the support of K. -/
def supportBox (E : Finset Lattice) (n : Lattice → ℕ) :=
  E.biUnion (fun x => (sphere (n x)).image (fun v => x - v))

lemma hit {x y : Lattice} (hx : x ∈ E) (hy : squaredLength (x-y) = n x) :
    y ∈ supportBox E n := by
  refine mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨x-y,?_,sub_sub_cancel _ _⟩⟩
  exact mem_sphere.mpr ((squaredLength_eq _).symm.trans hy)

lemma K_nonneg (E : Finset Lattice) (n : Lattice → ℕ) (y : Lattice) :
    0 ≤ K E n y := sum_nonneg fun x _ => by split <;> positivity

lemma K_zero (y : Lattice) (hy : y ∉ supportBox E n) : K E n y = 0 :=
  sum_eq_zero (fun _ hx => ite_eq_right (fun h => hy (hit hx h)))

theorem K_energy (E : Finset Lattice) (n : Lattice → ℕ) :
    Summable (fun y => K E n y ^ 2) ∧
      ∑' y, K E n y ^ 2 = ∑ y ∈ supportBox E n, K E n y ^ 2 := by
  have hz (y : Lattice) (hy : y ∉ supportBox E n) : K E n y ^ 2 = 0 := by
    rw [K_zero y hy]; norm_num
  exact ⟨summable_of_ne_finset_zero hz,tsum_eq_sum hz⟩

theorem support_slice {x : Lattice} (hx : x ∈ E) :
    (supportBox E n).filter (fun y => squaredLength (x-y) = n x) =
      (sphere (n x)).image (fun v => x-v) := by
  ext y
  rw [mem_filter, and_iff_right_of_imp (fun h => hit hx h)]
  constructor
  · exact fun h => mem_image.mpr ⟨x-y,mem_sphere.mpr ((squaredLength_eq _).symm.trans h),
      sub_sub_cancel _ _⟩
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    rw [sub_sub_cancel,squaredLength_eq,mem_sphere.mp hv]

theorem pairing (E : Finset Lattice) (n : Lattice → ℕ) (G : Lattice → ℝ) :
    ∑ y ∈ supportBox E n, K E n y * G y = ∑ x ∈ E, avgR (n x) G x := by
  simp only [K,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  simp_rw [ite_mul,zero_mul]
  rw [← sum_filter,support_slice hx,sum_image sub_right_injective.injOn,
    ← mul_sum,r4_eq,avgR,one_div,mul_comm,div_eq_mul_inv]

lemma minimum_loss {m s t d : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t) (hs : t < s)
    (he : s ^ 2 = t ^ 2 + 1) (hb : m*s ≤ 2*d) :
    m ≤ 4*d*(s-t) := by
  have hp : 0 < s+t := by linarith
  apply (mul_le_mul_iff_left₀ hp).mp
  calc
    _ ≤ m*(s+s) := mul_le_mul_of_nonneg_left (by linarith) hm
    _ ≤ 4*d := by linarith
    _ = _ := by rw [mul_assoc,mul_comm (s-t),← sq_sub_sq,he]; ring

/-- A weak (2,2) estimate on strict level sets controls every finite sum. -/
theorem weak_sum {B : ℝ} (hB : 0 ≤ B) {G : Lattice → ℝ} (hG : ∀ x, 0 ≤ G x)
    (h : ∀ t : ℝ, 0 < t → ∀ S : Finset Lattice, (∀ x ∈ S, t < G x) →
        t ^ 2 * S.card ≤ B) (E : Finset Lattice) :
    ∑ x ∈ E, G x ≤ 4 * Real.sqrt B * Real.sqrt E.card := by
  classical
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases hn : E.Nonempty
    · obtain ⟨x,hx,hmin⟩ := E.exists_min_image G hn
      have hb : G x * Real.sqrt E.card ≤ 2 * Real.sqrt B := by
        by_cases hp : 0 < G x
        · have hi := h (G x / 2) (by positivity) E (fun y hy => by linarith [hmin y hy])
          apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
          rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_pow,Real.sq_sqrt hB]
          linarith
        · rw [le_antisymm (not_lt.mp hp) (hG x),zero_mul]
          positivity
      have he : (E.card : ℝ) = (E.erase x).card + (1 : ℝ) := by
        exact_mod_cast (card_erase_add_one hx).symm
      have hl : Real.sqrt ((E.erase x).card : ℝ) < Real.sqrt (E.card : ℝ) :=
        Real.sqrt_lt_sqrt (by positivity) (by linarith)
      have hinc := minimum_loss (hG x) (Real.sqrt_nonneg _) hl
        (by rw [Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _)]; exact he) hb
      rw [← sum_erase_add E G hx]
      linarith only [hinc,ih _ (erase_ssubset hx)]
    · rw [not_nonempty_iff_eq_empty.mp hn]
      simp


def DualFor (A : ℕ → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (E : Finset Lattice) (n : Lattice → ℕ),
    (∀ x ∈ E, A (n x)) →
      Summable (fun y => K E n y ^ 2) ∧
        (∑' y, K E n y ^ 2) ≤ C * E.card

variable {A : ℕ → Prop}

theorem dual_of_weak22 (ha : ∃ m, A m)
    (h : ∃ C : ℝ, 0 < C ∧ Weak22 A C) : DualFor A := by
  obtain ⟨m,hm⟩ := ha
  obtain ⟨C,hC,hw⟩ := h
  refine ⟨16*C,by positivity,?_⟩
  intro E n hn
  obtain ⟨hs,hk⟩ := K_energy E n
  let F := K E n
  let f := toC F
  have hF : ∀ y, 0 ≤ F y := K_nonneg E n
  have hf : Summable (fun y => ‖f y‖ ^ 2) := by simpa only [f,norm_toC,sq_abs] using hs
  let D := ∑' y, F y ^ 2
  have hd : 0 ≤ D := tsum_nonneg (fun _ => sq_nonneg _)
  have he : ∑' y, ‖f y‖ ^ 2 = D := by simp only [D,f,norm_toC,sq_abs]
  have ht (t : ℝ) (ht : 0 < t) (S : Finset Lattice)
      (hS : ∀ x ∈ S, t < maximal A f x) : t ^ 2 * S.card ≤ C * D := by
    obtain ⟨hfin,hcard⟩ := hw f hf t ht
    rw [he] at hcard
    have hsub : (↑S : Set Point) ⊆ {x | t < maximal A f x} := fun x hx => hS x hx
    have hle := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset] at hle
    refine (mul_le_mul_of_nonneg_left
      ((show (S.card : ℝ) ≤ _ by exact_mod_cast hle).trans hcard) (sq_nonneg _)).trans_eq ?_
    field_simp
  have hpos (x : Point) : 0 ≤ maximal A f x :=
    (norm_nonneg _).trans (le_ciSup (bdd_avg_norm A hf x) ⟨m,hm⟩)
  have hb : D ≤ 4 * Real.sqrt (C * D) * Real.sqrt E.card := by
    refine le_trans ?_ (weak_sum (mul_nonneg hC.le hd) hpos ht E)
    change (∑' y, K E n y ^ 2) ≤ _
    rw [hk]
    simp_rw [sq (K E n _)]
    rw [pairing]
    apply sum_le_sum
    intro x hx
    rw [← norm_avg_real hF]
    exact le_ciSup (bdd_avg_norm A hf x) ⟨n x,hn x hx⟩
  refine ⟨hs,?_⟩
  change D ≤ _
  by_cases h0 : D = 0
  · rw [h0]; positivity
  apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne hd (Ne.symm h0))).mp
  refine (le_of_eq (sq D).symm).trans ((pow_le_pow_left₀ hd hb 2).trans_eq ?_)
  rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg hC.le hd),Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

theorem weak22_of_dual (hne : ∃ m, A m) (h : DualFor A) :
    ∃ C : ℝ, 0 < C ∧ Weak22 A C := by
  classical
  obtain ⟨C,hC,hk⟩ := h
  refine ⟨C,hC,?_⟩
  intro f hf t ht
  apply finite_ncard_of_finset_bound
  intro E hE
  have hwit (x : Point) (hx : x ∈ E) : ∃ m : ℕ, A m ∧ t < ‖avg m f x‖ :=
    (lt_maximal_iff hne hf x t).mp (hE hx)
  choose! n ho ha using hwit
  obtain ⟨_,hbound⟩ := hk E n ho
  let D := ∑' y, ‖f y‖ ^ 2
  have hd : 0 ≤ D := tsum_nonneg (fun _ => sq_nonneg _)
  have hlow : (E.card : ℝ) * t ≤
      ∑ y ∈ supportBox E n, K E n y * ‖f y‖ := by
    rw [pairing E n (fun y => ‖f y‖)]
    simpa only [sum_const,nsmul_eq_mul] using
      sum_le_sum (s := E) (f := fun _ => t) (g := fun x => avgR (n x) (fun y => ‖f y‖) x)
        (fun x hx => (ha x hx).le.trans (norm_avg_le _ _ _))
  have hhigh : ((E.card : ℝ)*t)^2 ≤ (C*E.card) * D := by
    refine (pow_le_pow_left₀ (by positivity) hlow 2).trans ?_
    refine (sum_mul_sq_le_sq_mul_sq (supportBox E n) (K E n) (fun y => ‖f y‖)).trans ?_
    rw [← (K_energy E n).2]
    exact mul_le_mul hbound (hf.sum_le_tsum _ (fun _ _ => sq_nonneg _))
      (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
  change (E.card : ℝ) ≤ C * (t ^ 2)⁻¹ * D
  by_cases h0 : E.card = 0
  · rw [h0,Nat.cast_zero]; positivity
  have hpos : 0 < (E.card : ℝ) := by positivity
  rw [← div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_right₀ hpos).mp
  nlinarith only [hhigh]

theorem weak_implies_dual (h : Endpoint) : Dual := by
  obtain ⟨C,hC,hk⟩ := dual_of_weak22 ⟨1,odd_one⟩ (endpoint_iff.mp h)
  exact ⟨C,hC,fun E n hn => hk E n (fun x hx => (hn x hx).2)⟩

theorem dual_implies_weak (h : Dual) : Endpoint := by
  obtain ⟨C,hC,hk⟩ := h
  exact endpoint_iff.mpr (weak22_of_dual ⟨1,odd_one⟩
    ⟨C,hC,fun E n hn => hk E n (fun x hx => ⟨(hn x hx).pos,hn x hx⟩)⟩)

theorem admissible_dual : DualFor Admissible :=
  dual_of_weak22 ⟨1,admissible_one⟩ admissibleEndpoint

theorem equivalence : Endpoint ↔ Dual := ⟨weak_implies_dual, dual_implies_weak⟩

theorem dual_answer : Dual := weak_implies_dual answer


end Odd4.Question
