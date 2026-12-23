module

public import Odd4.Weighted.Below.Delta

/-!
# Many spheres of comparable size in each valuation

Among the `N` odd integers from `2N+1` through `4N-1`, at least half
have divisor sum at most `32N`. For every valuation `j` the corresponding
spheres have at least `N²` points in total. Each sphere has at most
`768N` points. This supplies a family at a common height for the weak
endpoint test.
-/

@[expose] public section

namespace Odd4.Weighted.Below

open Finset Odd4.Jacobi

theorem divisorSum_total (N : ℕ) : (∑ a ∈ Icc 1 N, divisorSum a) ≤ N^2 := by
  have hsingle (a : ℕ) (ha : a ∈ Icc 1 N) :
      divisorSum a = ∑ d ∈ Icc 1 N, if d ∣ a then d else 0 := by
    have hdiv : a.divisors = (Icc 1 N).filter fun d => d ∣ a := by
      ext d
      rw [Nat.mem_divisors,mem_filter,mem_Icc]
      obtain ⟨ha₀,haN⟩ := mem_Icc.mp ha
      exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 ha₀,(Nat.le_of_dvd ha₀ h.1).trans haN⟩,h.1⟩,
        fun h => ⟨h.2,Nat.ne_of_gt ha₀⟩⟩
    rw [divisorSum,hdiv,sum_filter]
  have hcount (d : ℕ) (hd : d ∈ Icc 1 N) :
      (∑ a ∈ Icc 1 N, if d ∣ a then d else 0) ≤ N := by
    let T := (Icc 1 N).filter fun a => d ∣ a
    have hd₀ : 0 < d := (mem_Icc.mp hd).1
    have ht : T.card ≤ (Icc 1 (N/d)).card := by
      apply card_le_card_of_injOn (fun a : ℕ => a/d)
      · intro a ha
        obtain ⟨ha,hd⟩ := mem_filter.mp ha
        obtain ⟨ha₀,haN⟩ := mem_Icc.mp ha
        exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha₀ hd) hd₀,
          Nat.div_le_div_right haN⟩
      · intro a ha b hb he
        exact (Nat.div_mul_cancel (mem_filter.mp ha).2).symm.trans
          ((congrArg (· * d) he).trans (Nat.div_mul_cancel (mem_filter.mp hb).2))
    rw [Nat.card_Icc,Nat.add_sub_cancel] at ht
    rw [← sum_filter,sum_const,smul_eq_mul]
    exact (Nat.mul_le_mul_right d ht).trans (Nat.div_mul_le_self _ _)
  rw [sum_congr rfl hsingle,sum_comm]
  exact (sum_le_sum hcount).trans (by simp [Nat.card_Icc,pow_two])

def oddInterval (N : ℕ) : Finset ℕ :=
  (range N).image (fun k => 2 * (N+k) + 1)

def good (N : ℕ) : Finset ℕ :=
  (oddInterval N).filter fun a => divisorSum a ≤ 32*N

def block (j N : ℕ) : Finset Point :=
  (good N).biUnion fun a => sphere (2^j*a)

lemma oddInterval_card (N : ℕ) : (oddInterval N).card = N := by
  rw [oddInterval,card_image_of_injective,card_range]
  exact fun x y h => by omega

lemma oddInterval_data {N a : ℕ} (h : a ∈ oddInterval N) :
    Odd a ∧ 2*N < a ∧ a < 4*N := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp h
  have := mem_range.mp hk
  exact ⟨⟨N+k,rfl⟩,by omega,by omega⟩

lemma good_card {N : ℕ} (hN : 0 < N) : N ≤ 2 * (good N).card := by
  let bad := (oddInterval N).filter (fun a => ¬ divisorSum a ≤ 32*N)
  have hsub : bad ⊆ Icc 1 (4*N) := by
    intro a ha
    obtain ⟨_,h₁,h₂⟩ := oddInterval_data (mem_filter.mp ha).1
    exact mem_Icc.mpr ⟨by omega,h₂.le⟩
  have hsum : 32*N * bad.card ≤ (4*N)^2 := by
    calc
      _ = ∑ _ ∈ bad, 32*N := by simp [mul_comm]
      _ ≤ ∑ a ∈ bad, divisorSum a :=
        sum_le_sum fun a ha => le_of_not_ge (mem_filter.mp ha).2
      _ ≤ ∑ a ∈ Icc 1 (4*N), divisorSum a := sum_le_sum_of_subset hsub
      _ ≤ _ := divisorSum_total _
  have hb : 2 * bad.card ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 16*N by positivity)
    convert hsum using 1 <;> ring
  have ht : (good N).card + bad.card = (oddInterval N).card :=
    card_filter_add_card_filter_not _
  rw [oddInterval_card] at ht
  omega

lemma good_sphere {N a : ℕ} (ha : a ∈ good N) (j : ℕ) :
    8*N ≤ (sphere (2^j*a)).card ∧ (sphere (2^j*a)).card ≤ 768*N := by
  obtain ⟨ha,hu⟩ := mem_filter.mp ha
  obtain ⟨ho,hlo,_⟩ := oddInterval_data ha
  have hsum : a ≤ divisorSum a := by
    have hm : a ∈ a.divisors := Nat.mem_divisors_self _ (by omega)
    exact single_le_sum (f := fun d => d) (fun d _ => Nat.zero_le d) hm
  cases j with
  | zero =>
    rw [pow_zero,one_mul,jacobi (admissible_of_odd ho)]
    change 8*N ≤ 8*divisorSum a ∧ 8*divisorSum a ≤ 768*N
    omega
  | succ j =>
    rw [jacobi_two_pow_succ_mul j ho]
    change 8*N ≤ 24*divisorSum a ∧ 24*divisorSum a ≤ 768*N
    omega

lemma sphere_unique {n m : ℕ} {x : Point} (hn : x ∈ sphere n) (hm : x ∈ sphere m) :
    n = m := Int.ofNat_inj.mp ((mem_sphere.mp hn).symm.trans (mem_sphere.mp hm))

lemma block_card (j : ℕ) {N : ℕ} (hN : 0 < N) : N^2 ≤ (block j N).card := by
  have hdis : Set.PairwiseDisjoint (↑(good N) : Set ℕ) (fun a => sphere (2^j*a)) := by
    intro a _ b _ hne
    exact disjoint_left.mpr fun x hx hy =>
      hne (mul_left_cancel₀ (by positivity : (2 : ℕ)^j ≠ 0) (sphere_unique hx hy))
  rw [block,card_biUnion hdis]
  calc
    _ ≤ 2 * (good N).card * N := by rw [pow_two]; exact Nat.mul_le_mul_right _ (good_card hN)
    _ ≤ 8 * (good N).card * N := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    _ = ∑ _ ∈ good N, 8*N := by rw [sum_const,smul_eq_mul]; ring
    _ ≤ _ := sum_le_sum fun a ha => (good_sphere ha j).1

lemma block_witness {j N : ℕ} {x : Point} (hx : x ∈ block j N) :
    ∃ a : ℕ, Odd a ∧ 2*N < a ∧ a < 4*N ∧
      x ∈ sphere (2^j*a) ∧ (sphere (2^j*a)).card ≤ 768*N := by
  obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
  obtain ⟨ho,hlo,hhi⟩ := oddInterval_data (mem_filter.mp ha).1
  exact ⟨a,ho,hlo,hhi,hx,(good_sphere ha j).2⟩

lemma valuation_unique {j k a b : ℕ} (ha : Odd a) (hb : Odd b) (h : 2^j*a = 2^k*b) :
    j = k := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [pow_zero,one_mul,pow_succ',mul_assoc] at h
      exact (ha.not_two_dvd_nat ⟨_,h⟩).elim
  | succ j ih =>
    cases k with
    | zero =>
      rw [pow_zero,one_mul,pow_succ',mul_assoc] at h
      exact (hb.not_two_dvd_nat ⟨_,h.symm⟩).elim
    | succ k =>
      rw [pow_succ' 2 j, pow_succ' 2 k, mul_assoc, mul_assoc] at h
      exact congrArg Nat.succ (ih (mul_left_cancel₀ (by decide : (2 : ℕ) ≠ 0) h))

lemma block_disjoint {j k : ℕ} (hjk : j ≠ k) (N M : ℕ) :
    Disjoint (block j N) (block k M) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,ha,_,_,hxa,_⟩ := block_witness hx
  obtain ⟨b,hb,_,_,hxb,_⟩ := block_witness hy
  exact hjk (valuation_unique ha hb (sphere_unique hxa hxb))

end Odd4.Weighted.Below
