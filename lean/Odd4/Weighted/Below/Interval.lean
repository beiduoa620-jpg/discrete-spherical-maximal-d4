module

public import Odd4.Weighted.Below.Delta

/-!
# A common interval test for both strong lower bounds

The input is supported on a segment of the first coordinate axis.
At each tested center two distinct points of the sphere send the
center into this segment. A largest summand can remove at most one.
The three remaining coordinates of each center distinguish the
valuation, so tests for different valuations are disjoint.
-/

@[expose] public section

noncomputable section

namespace Odd4.Weighted.Below

open Finset

def indicator (S : Finset Point) (x : Point) : ℂ := if x ∈ S then 1 else 0

lemma indicator_summable (S : Finset Point) {p : ℝ} (hp : 0 < p) :
    Summable (fun x => ‖indicator S x‖^p) := by
  apply summable_of_ne_finset_zero (s := S)
  intro x hx
  simp [indicator,hx,Real.zero_rpow hp.ne']

lemma indicator_tsum (S : Finset Point) {p : ℝ} (hp : 0 < p) :
    (∑' x, ‖indicator S x‖^p) = (S.card : ℝ) := by
  rw [tsum_eq_sum (s := S)]
  · calc
      _ = ∑ _ ∈ S, (1 : ℝ) :=
        sum_congr rfl (fun x hx => by simp [indicator,hx])
      _ = _ := by simp
  · intro x hx
    simp [indicator,hx,Real.zero_rpow hp.ne']

private lemma norm_avg_indicator (n : ℕ) (S : Finset Point) (x : Point) :
    ‖avg n (indicator S) x‖ = avgR n (fun y => ‖indicator S y‖) x := by
  have he : (∑ v ∈ sphere n, indicator S (x-v)) =
      ((∑ v ∈ sphere n, ‖indicator S (x-v)‖ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply sum_congr rfl
    intro v _
    unfold indicator
    split <;> simp
  rw [avg,avgR,norm_div,Complex.norm_natCast,he,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]

lemma two_hits {n : ℕ} {S : Finset Point} {x u v : Point}
    (hu : u ∈ sphere n) (hv : v ∈ sphere n) (hne : u ≠ v)
    (hxu : x-u ∈ S) (hxv : x-v ∈ S) (b : Bool) :
    (1 : ℝ) / (sphere n).card ≤ value b n (indicator S) x := by
  let F := fun y => ‖indicator S y‖
  have h₀ (y : Point) : 0 ≤ F y := norm_nonneg _
  have hsum : 2 ≤ ∑ z ∈ sphere n, F (x-z) := by
    have hsub : ({u,v} : Finset Point) ⊆ sphere n := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hu
      · rw [mem_singleton.mp hz]
        exact hv
    calc
      _ = ∑ z ∈ ({u,v} : Finset Point), F (x-z) := by
        simp [F,indicator,hxu,hxv,hne]
        norm_num
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => h₀ _)
  have hmax : largest n F x ≤ 1 := by
    obtain ⟨z,_,hz⟩ := largest_attained n F x
    rw [hz]
    unfold F indicator
    split <;> simp
  have ht : (1 : ℝ) / (sphere n).card ≤ trim n F x := by
    rw [trim]
    exact div_le_div_of_nonneg_right (by linarith) (card_sphere_pos n).le
  cases b with
  | true => exact ht
  | false =>
    rw [value_false,norm_avg_indicator]
    exact ht.trans (trim_le_avgR n h₀ x)

/-- The first coordinate can be given either sign. The side coordinates
determine its positive magnitude, so they also determine `j`. -/
structure Hit (j : ℕ) where
  a : ℤ
  b : ℤ
  c : ℤ
  positive : 0 < a
  recover : a = if b = 0 then 1 else b
  radius : a^2 + b^2 + c^2 + c^2 = (2 : ℤ)^j

theorem exists_hit (j : ℕ) : Nonempty (Hit j) := by
  cases j with
  | zero => exact ⟨⟨1,0,0,by decide,rfl,by norm_num⟩⟩
  | succ j =>
    rcases Nat.even_or_odd j with ⟨k,hk⟩ | ⟨k,hk⟩
    · refine ⟨⟨2^k,2^k,0,by positivity,?_,?_⟩⟩
      · simp [show (2 : ℤ)^k ≠ 0 by positivity]
      · rw [hk,pow_succ,pow_add]
        ring
    · refine ⟨⟨2^k,2^k,2^k,by positivity,?_,?_⟩⟩
      · simp [show (2 : ℤ)^k ≠ 0 by positivity]
      · rw [hk,two_mul k,pow_succ,pow_succ,pow_add]
        ring

def hit (j : ℕ) : Hit j := Classical.choice (exists_hit j)

def center (q : ℕ × ℕ) : Point :=
  ![(q.2 : ℤ), (hit q.1).b, (hit q.1).c, (hit q.1).c]

lemma center_injective : Function.Injective center := by
  rintro ⟨j,t⟩ ⟨k,s⟩ he
  have ht : (t : ℤ) = s := congrFun he 0
  have hb : (hit j).b = (hit k).b := congrFun he 1
  have hc : (hit j).c = (hit k).c := congrFun he 2
  have ha : (hit j).a = (hit k).a := by rw [(hit j).recover,hb,← (hit k).recover]
  have hpow : (2 : ℤ)^j = 2^k := by rw [← (hit j).radius,← (hit k).radius,ha,hb,hc]
  have hj : j = k := Nat.pow_right_injective (by decide : 2 ≤ 2) (by exact_mod_cast hpow)
  exact Prod.ext hj (Int.ofNat_inj.mp ht)

def segment (L : ℕ) : Finset Point :=
  (Icc (-(L : ℤ)) (2 * (L : ℤ))).image (fun t => ![t,0,0,0])

lemma segment_card {L : ℕ} (hL : 0 < L) : (segment L).card ≤ 4 * L := by
  refine card_image_le.trans ?_
  rw [Int.card_Icc]
  omega

theorem segment_value {j t L : ℕ} (ha : (hit j).a ≤ L) (ht : t < L) (b : Bool) :
    (1 : ℝ) / 24 ≤ value b (2^j) (indicator (segment L)) (center (j,t)) := by
  let v (a : ℤ) : Point := ![a,(hit j).b,(hit j).c,(hit j).c]
  have hmem (a : ℤ) (he : a^2 = (hit j).a^2) : v a ∈ sphere (2^j) := by
    rw [mem_sphere,Q_eq]
    change a^2 + (hit j).b^2 + (hit j).c^2 + (hit j).c^2 = _
    rw [he,(hit j).radius,Nat.cast_pow,Nat.cast_ofNat]
  have hseg (a : ℤ) (hle : |a| ≤ (L : ℤ)) : center (j,t) - v a ∈ segment L := by
    apply mem_image.mpr
    refine ⟨(t : ℤ)-a,mem_Icc.mpr ?_,?_⟩
    · have := abs_le.mp hle
      omega
    · funext i
      fin_cases i <;> simp [center,v]
  have hp := (hit j).positive
  have hne : v (hit j).a ≠ v (-(hit j).a) := by
    intro he
    have h : (hit j).a = -(hit j).a := congrFun he 0
    omega
  refine le_trans (one_div_le_one_div_of_le (card_sphere_pos (2^j))
    (by exact_mod_cast sphere_card_pow_le j)) ?_
  exact two_hits (hmem _ rfl) (hmem _ (neg_sq _)) hne
    (hseg _ (by rw [abs_of_pos hp]; exact ha))
    (hseg _ (by rw [abs_neg,abs_of_pos hp]; exact ha)) b

end Odd4.Weighted.Below
