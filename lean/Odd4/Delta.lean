module

public import Odd4.Delta.Decay
public import Odd4.Low.Window

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Delta

/-!
# A finite version of the decomposition (2.5)

The weights in this file are explicit. Their bounds follow from Poisson
summation and the two-grid cancellation. All identities below use the
probability average with its actual denominator.
-/

open Odd4.Low

def weights : Weights where
  h R q m := ∑ t ∈ freq R, dft R (raw R q) t * phase R t m
  H R q t := dft R (raw R q) t
  c _ := 1 / 256

theorem weights_eq_raw {R : ℕ} (hR : 0 < R) (q : ℕ) (m : ℤ)
    (hm : |m| ≤ 80 * (R : ℤ) ^ 2) :
    weights.h R q m = raw R q m := dft_inversion hR _ (freq_mem hR hm)

theorem weight_laws : ∃ A, WeightLaws weights A := by
  obtain ⟨C, _, hφ, hw⟩ := both_sample_bounds
  refine ⟨bound C, bound_ge_one hφ.nonneg, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _
    exact le_trans (show ‖(1 : ℂ) / 256‖ ≤ 1 by norm_num) (bound_ge_one hφ.nonneg)
  · intro R q _ _ _ m
    rfl
  · intro R q hR hq _ m hm hm'
    have hr : 0 < R := by omega
    exact (weights_eq_raw hr q m hm').trans (raw_support hr hq m hm)
  · exact fun _ _ hR hq hq' _ ht => dft_raw_decay hR hq hq' hφ hw ht
  · exact fun _ _ hR hq hq' _ ht => dft_raw_compare hR hq hq' hφ hw ht

theorem weights_delta {R : ℕ} (hR : 64 ≤ R) (m : ℤ) (hm : |m| ≤ 80 * (R : ℤ) ^ 2) :
    ∑ q ∈ Icc 1 (2 * R), weights.h R q m * ram q m =
      if m = 0 then (R : ℂ) ^ 2 else 0 := by
  simpa only [weights_eq_raw (by omega : 0 < R) _ m hm] using delta_raw hR m

theorem sum_kernel {R n : ℕ} (hR : 64 ≤ R) (hn : n ≤ 4 * R ^ 2)
    {v : Point} (hv : v ∈ cube (4 * R)) :
    ∑ q ∈ Icc 1 (2 * R), kernel weights R q n v =
      if v ∈ sphere n then (R : ℂ) ^ 2 else 0 := by
  obtain ⟨A, hW⟩ := weight_laws
  calc
    _ = ∑ q ∈ Icc 1 (2 * R), weights.h R q (Q v - n) * ram q (Q v - n) :=
      sum_congr rfl (fun _ hq => kernel_eq_of_support hW hR (mem_Icc.mp hq).1
        (mem_Icc.mp hq).2 hn hv)
    _ = _ := by
      rw [weights_delta hR _ (abs_Q_sub_le hn hv)]
      simp only [sub_eq_zero, mem_sphere]

theorem sphere_subset {R n : ℕ} (hn : n ≤ 4 * R ^ 2) : sphere n ⊆ cube (4 * R) := by
  intro v hv
  apply mem_cube_of_Q_le
  rw [mem_sphere.mp hv]
  have hn' : (n : ℤ) ≤ 4 * (R : ℤ) ^ 2 := by exact_mod_cast hn
  push_cast
  nlinarith [sq_nonneg (R : ℤ)]

theorem sum_D {R n : ℕ} (hR : 64 ≤ R) (hn : n ≤ 4 * R ^ 2)
    (f : Point → ℂ) (x : Point) :
    ∑ q ∈ Icc 1 (2 * R), D weights R q n f x = avg n f x := by
  have hr : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs : ((sphere n).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (sphere_card_pos n).ne'
  unfold D
  rw [← mul_sum, sum_comm]
  have hsum : (∑ v ∈ cube (4 * R), ∑ q ∈ Icc 1 (2 * R), kernel weights R q n v * f (x - v))
      = (R : ℂ) ^ 2 * ∑ v ∈ sphere n, f (x - v) := by
    rw [mul_sum]
    symm
    refine sum_subset_zero_on_sdiff (sphere_subset hn) ?_ ?_
    · intro v hv
      obtain ⟨hv', hv''⟩ := mem_sdiff.mp hv
      rw [← sum_mul, sum_kernel hR hn hv', ite_eq_right hv'', zero_mul]
    · intro v hv
      rw [← sum_mul, sum_kernel hR hn (sphere_subset hn hv), ite_eq_left hv]
  rw [hsum, avg]
  field_simp

theorem split_denominators (W : Weights) (R n : ℕ) (f : Point → ℂ) (x : Point) :
    L W R n f x + T W R n f x = ∑ q ∈ Icc 1 (2 * R), D W R q n f x := by
  have hcut : smallCut R ≤ R := Nat.div_le_self _ _
  have he : Icc 1 (smallCut R) ∪ Ioc (smallCut R) (2 * R) = Icc 1 (2 * R) := by
    ext q
    simp only [mem_union, mem_Icc, mem_Ioc]
    omega
  have hdis : Disjoint (Icc 1 (smallCut R)) (Ioc (smallCut R) (2 * R)) := by
    rw [disjoint_left]
    exact fun _ h h' => (not_lt_of_ge (mem_Icc.mp h).2) (mem_Ioc.mp h').1
  unfold L T
  rw [← sum_union hdis, he]

/-- This identity has no harmonic-analysis premise. -/
theorem avg_split {R n : ℕ} (hR : 64 ≤ R) (hn : n ≤ 4 * R ^ 2)
    (f : Point → ℂ) (x : Point) :
    avg n f x = L weights R n f x + T weights R n f x :=
  (sum_D hR hn f x).symm.trans (split_denominators weights R n f x).symm

end Odd4.Delta

