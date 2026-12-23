module

public import Odd4.Main

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Dyadic

/-!
# The exact cost of a finite set of dyadic scales

The dyadic scale of n is k when 4^k ≤ n < 4^(k+1). A single removed
summand costs a bounded amount of energy at that scale. The trimmed
maximal theorem applies to all the scales at once. Conversely the mass
at the origin forces a fixed cost at every chosen scale.
-/

open Odd4.Assembly Odd4.Large

def selected (A : ℕ → Prop) (I : Finset ℕ) (m : ℕ) := A m ∧ index m ∈ I

variable {A : ℕ → Prop} {I : Finset ℕ} {m k : ℕ} {f : Point → ℂ}

theorem separation {i j : ℕ} (h : i < j) :
    4 * ((2 : ℕ) ^ i) ^ 2 ≤ (2 ^ j) ^ 2 := by
  have h' := Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2)
    (show i + 1 ≤ j from h)
  rw [pow_succ'] at h'
  exact le_trans (le_of_eq (show 4 * ((2:ℕ)^i)^2 = (2 * 2 ^ i)^2 by ring))
    (Nat.pow_le_pow_left h' 2)

theorem index_eq (hm : Admissible m) (hl : (2 ^ k) ^ 2 ≤ m)
    (hu : m < 4 * (2 ^ k) ^ 2) : index m = k := by
  have hd := dyadic hm
  exact le_antisymm
    (le_of_not_gt (fun h => hu.not_ge ((separation h).trans hd.1)))
    (le_of_not_gt (fun h => hd.2.not_ge ((separation h).trans hl)))

theorem nonempty (ha : ∀ m, Odd m → A m) (hi : I.Nonempty) : ∃ m, selected A I m := by
  obtain ⟨k,hk⟩ := hi
  let N := ((2 : ℕ)^k)^2
  have hp : 0 < N := by unfold N; positivity
  have ho : Odd (2*N+1) := ⟨N,rfl⟩
  exact ⟨_,ha _ ho,(index_eq (admissible_of_odd ho)
    (show N ≤ 2*N+1 by omega) (show 2*N+1 < 4*N by omega)).symm ▸ hk⟩

theorem attained (ha : ∀ m, Odd m → A m) (hb : ∀ m, A m → Admissible m)
    (hi : I.Nonempty) (hf : Summable (fun y => ‖f y‖ ^ 2)) (x : Point) :
    ∃ m, selected A I m ∧ maximal (selected A I) f x = ‖avg m f x‖ := by
  classical
  let S := (range (4 * (2 ^ I.sup id) ^ 2)).filter (selected A I)
  have hmem (m : ℕ) : m ∈ S ↔ selected A I m := by
    unfold S
    rw [mem_filter]
    refine and_iff_right_of_imp fun h => mem_range.mpr ?_
    have hk : index m ≤ I.sup id := le_sup (f := id) h.2
    exact (dyadic (hb m h.1)).2.trans_le (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hk) _))
  obtain ⟨m,hm⟩ := nonempty ha hi
  obtain ⟨u,hu,hmax⟩ := S.exists_max_image (fun m => ‖avg m f x‖) ⟨m,(hmem m).mpr hm⟩
  let j : {m // selected A I m} := ⟨u,(hmem u).mp hu⟩
  have : Nonempty {m // selected A I m} := ⟨j⟩
  exact ⟨u,j.property,le_antisymm
    (ciSup_le (fun k => hmax k.val ((hmem _).mpr k.property)))
    (le_ciSup (bdd_avg_norm _ hf x) j)⟩

def removed (m : ℕ) (F : Point → ℝ) (x : Point) :=
  largest m F x / (sphere m).card

lemma removed_point {R : ℕ} (hr : 0 < R) (hm : Admissible m)
    (hl : R ^ 2 ≤ m) (hu : m < 4 * R ^ 2) (F : Point → ℝ) (x : Point) :
    removed m F x ^ 2 ≤ (∑ v ∈ cube (3*R), F (x-v) ^ 2) / (R : ℝ) ^ 4 := by
  obtain ⟨v,hv,he⟩ := largest_attained m F x
  have hm' : (R : ℝ) ^ 2 ≤ (sphere m).card :=
    (by exact_mod_cast hl : (R:ℝ)^2 ≤ m).trans ((le_mul_of_one_le_left
      (Nat.cast_nonneg _) (by norm_num : (1 : ℝ) ≤ 8)).trans (sphere_lower_real hm))
  rw [removed,he,div_pow]
  refine le_trans (div_le_div_of_nonneg_left (sq_nonneg (F (x-v)))
    (by positivity : 0 < (R : ℝ) ^ 4) ?_) (div_le_div_of_nonneg_right ?_ (by positivity))
  · simpa only [← pow_mul] using pow_le_pow_left₀ (by positivity) hm' 2
  · exact single_le_sum (f := fun v => F (x-v) ^ 2) (fun _ _ => sq_nonneg _)
      (sphere_mem_three hu.le hv)


lemma one_scale {F : Point → ℝ} (hs : Summable fun y => F y ^ 2)
    (E : Finset Point) (n : Point → ℕ)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ index (n x) = k) :
    ∑ x ∈ E, removed (n x) F x ^ 2 ≤ 7 ^ 4 * energy F := by
  let R := 2 ^ k
  have hr : 0 < R := pow_pos (by decide) _
  have hp (x : Point) (hx : x ∈ E) :
      removed (n x) F x ^ 2 ≤ (∑ v ∈ cube (3*R), F (x-v) ^ 2) / (R : ℝ) ^ 4 := by
    obtain ⟨ha,hk⟩ := hn x hx
    have hd := dyadic ha
    rw [hk] at hd
    exact removed_point hr ha hd.1 hd.2 F x
  have hc : (cube (3*R)).card ≤ (7*R)^4 := by
    rw [card_cube]
    exact Nat.pow_le_pow_left (by omega) _
  refine (sum_le_sum hp).trans ?_
  rw [← sum_div,sum_comm,div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ _v ∈ cube (3*R), energy F := sum_le_sum fun v _ => translated_energy E v hs
    _ = ((cube (3*R)).card : ℝ) * energy F := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (7*(R : ℝ))^4 * energy F :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (energy_nonneg _)
    _ = _ := by ring

theorem removed_energy {F : Point → ℝ} (hs : Summable fun y => F y ^ 2)
    (E : Finset Point) (n : Point → ℕ)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ index (n x) ∈ I) :
    ∑ x ∈ E, removed (n x) F x ^ 2 ≤ I.card * (7 ^ 4 * energy F) := by
  have hm : ∀ x ∈ E, index (n x) ∈ I := fun x hx => (hn x hx).2
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ _ ∈ I, 7 ^ 4 * energy F := by
      apply sum_le_sum
      intro j _
      exact one_scale (k := j) hs _ n fun x hx =>
        ⟨(hn x (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem upper {C : ℝ} (hC : 0 ≤ C) (h : LinearizedTrim C)
    (ha : ∀ m, Odd m → A m) (hb : ∀ m, A m → Admissible m) (hi : I.Nonempty)
    (hf : Summable (fun y => ‖f y‖ ^ 2)) :
    Summable (fun x => maximal (selected A I) f x ^ 2) ∧
      (∑' x, maximal (selected A I) f x ^ 2) ≤
        (2 * (C + 7 ^ 4)) * I.card * ∑' y, ‖f y‖ ^ 2 := by
  let F : Point → ℝ := fun y => ‖f y‖
  have hF : ∀ y, 0 ≤ F y := fun _ => norm_nonneg _
  have hsum (E : Finset Point) :
      ∑ x ∈ E, maximal (selected A I) f x ^ 2 ≤ 2 * (C + 7 ^ 4) * I.card * energy F := by
    choose n hn he using attained ha hb hi hf
    have hpos (x : Point) : Admissible (n x) := hb _ (hn x).1
    have hu (x : Point) (_hx : x ∈ E) :
        maximal (selected A I) f x ^ 2 ≤ 2 * (trim (n x) F x ^ 2 + removed (n x) F x ^ 2) := by
      rw [he x]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_avg_le _ _ _) 2).trans ?_
      change avgR (n x) F x ^ 2 ≤ _
      rw [← trim_add_largest,removed]
      nlinarith [sq_nonneg (trim (n x) F x - largest (n x) F x / (sphere (n x)).card)]
    refine (sum_le_sum hu).trans ?_
    rw [← mul_sum,sum_add_distrib]
    have ht := h F hF hf E n (fun x _ => hpos x)
    have hr := removed_energy (I := I) (F := F) hf E n
      (fun x _ => ⟨hpos x,(hn x).2⟩)
    have hcard : (1 : ℝ) ≤ I.card := by exact_mod_cast card_pos.mpr hi
    linarith only [ht,hr,le_mul_of_one_le_right (mul_nonneg hC (energy_nonneg F)) hcard]
  have hs := summable_of_sum_le (fun _ => sq_nonneg _) hsum
  exact ⟨hs, hs.tsum_le_of_sum_le hsum⟩


def annulus (i : ℕ) : Finset Point := Weighted.Below.block 0 ((2 ^ i) ^ 2)

lemma annulus_data {x : Point} (hx : x ∈ annulus k) :
    ∃ m : ℕ, Odd m ∧ index m = k ∧ x ∈ sphere m ∧
      (sphere m).card ≤ 768 * (2 ^ k)^2 := by
  obtain ⟨m,hm,hl,hu,hs,hc⟩ := Weighted.Below.block_witness hx
  rw [pow_zero,one_mul] at hs hc
  exact ⟨m,hm,index_eq (admissible_of_odd hm) (by omega) hu,hs,hc⟩

theorem annulus_disjoint (I : Finset ℕ) : Set.PairwiseDisjoint (↑I : Set ℕ) annulus := by
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨m,_,hi,hx,_⟩ := annulus_data hx
  obtain ⟨n,_,hj,hy,_⟩ := annulus_data hy
  exact hij (hi.symm.trans ((congrArg index (Weighted.Below.sphere_unique hx hy)).trans hj))

theorem unit_cost (ha : ∀ m, Odd m → A m) (hk : k ∈ I) :
    (1/768 : ℝ)^2 ≤ ∑ x ∈ annulus k, maximal (selected A I) delta x ^ 2 := by
  let N := ((2 : ℕ)^k)^2
  have hn : 0 < N := by unfold N; positivity
  have hc : N^2 ≤ (annulus k).card := Weighted.Below.block_card 0 hn
  calc
    _ = (N : ℝ)^2 * (1 / (768 * (N : ℝ)))^2 := by field_simp
    _ ≤ ((annulus k).card : ℝ) * (1 / (768 * (N : ℝ)))^2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)
    _ = ∑ _ ∈ annulus k, (1 / (768 * (N : ℝ)))^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro x hx
      obtain ⟨m,ho,hi,hx',hc'⟩ := annulus_data hx
      have hmem : selected A I m := ⟨ha _ ho,hi.symm ▸ hk⟩
      apply pow_le_pow_left₀ (by positivity)
      calc
        _ ≤ 1 / ((sphere m).card : ℝ) :=
          one_div_le_one_div_of_le (card_sphere_pos _) (by exact_mod_cast hc')
        _ = ‖avg m delta x‖ := (norm_avg_delta hx').symm
        _ ≤ _ := le_ciSup (bdd_avg_norm (selected A I) delta_summable_sq x) ⟨m,hmem⟩

/-- A uniform upper bound on p = 2 powers and a matching lower bound
on the same scale sets from one fixed vector of norm one. -/
theorem sharp_growth :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ (∑' y, ‖delta y‖ ^ 2) = 1 ∧
      ∀ A : ℕ → Prop, (∀ m, Odd m → A m) → (∀ m, A m → Admissible m) →
      ∀ I : Finset ℕ, I.Nonempty →
        c * I.card ≤ (∑' x, maximal (selected A I) delta x ^ 2) ∧
        ∀ f : Point → ℂ, Summable (fun y => ‖f y‖ ^ 2) →
          Summable (fun x => maximal (selected A I) f x ^ 2) ∧
            (∑' x, maximal (selected A I) f x ^ 2) ≤ C * I.card * ∑' y, ‖f y‖ ^ 2 := by
  obtain ⟨C,hC,h⟩ := linearized_trim
  refine ⟨(1/768)^2, 2 * (C+7^4), by norm_num,by positivity,?_,?_⟩
  · simpa using delta_tsum (by norm_num : (0 : ℝ) < 2)
  intro A ha hb I hi
  refine ⟨?_,fun f hf => upper hC h ha hb hi hf⟩
  have hs := (upper hC h ha hb hi delta_summable_sq).1
  refine le_trans ?_ (hs.sum_le_tsum (I.biUnion annulus) (fun _ _ => sq_nonneg _))
  rw [sum_biUnion (annulus_disjoint I)]
  simpa only [sum_const,nsmul_eq_mul,mul_comm ((I.card : ℝ))] using
    (sum_le_sum (s := I) (fun _ hk => unit_cost ha hk))


end Odd4.Dyadic
