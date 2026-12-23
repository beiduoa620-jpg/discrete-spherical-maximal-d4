module

public import Odd4.Geometry.Normal
public import Mathlib.Data.Nat.Sqrt

/-!
# Second moment for short normal vectors

The primitive normal of maximum coordinate `m` occurs for at most a
constant times `P^5 * R * m²` inputs. At those inputs the hyperplane
count is at most `P^15 * R³ / m`. Thus every individual value of `m`
costs at most `P^35 * R^7` in the second moment.
-/

@[expose] public section

namespace Odd4.Geometry

open Odd4.Recovery Finset Function

variable {P R m g : ℕ} {w : Point} {i : Fin 4} {Y : Finset Point}

private lemma factor_size {u : Point} (hu : VecSize P R 3 1 u)
    (hi : |w i| = (m : ℤ)) (he : u = (g : ℤ) • w) : g*m ≤ P^3 * R := by
  have h := (hu i).abs_le_one
  rw [he,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg g),hi] at h
  exact_mod_cast h

private lemma shell_mem (hm : 0 < m) (hw : w ∈ cube m) (hi : |w i| = (m : ℤ)) :
    w ∈ cube m \ cube (m-1) := by
  refine mem_sdiff.mpr ⟨hw,?_⟩
  intro h
  have h' := abs_le.mpr (mem_cube.mp h i)
  omega

/-- The scalar multiplying a primitive normal has at most `P^3*R/m`
choices, and the primitive normal lies on a cube shell of size `O(m³)`. -/
private theorem normal_multiplicity (p : Budget P R)
    {h : Point → Point} (hinj : Injective h) (hm : 0 < m)
    {g : Point → ℕ} {w : Point → Point}
    (hg : ∀ y ∈ Y, 0 < g y) (hb : ∀ y ∈ Y, g y * m ≤ P^3 * R)
    (hw : ∀ y ∈ Y, w y ∈ cube m \ cube (m-1))
    (he : ∀ y ∈ Y, h y = (g y : ℤ) • w y) :
    Y.card ≤ P^5 * R * m^2 := by
  let T := Icc 1 (P^3*R/m) ×ˢ (cube m \ cube (m-1))
  have hcard : Y.card ≤ T.card := by
    apply card_le_card_of_injOn (fun y => (g y,w y))
    · intro y hy
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨hg _ hy,(Nat.le_div_iff_mul_le hm).mpr (hb _ hy)⟩,
        hw _ hy⟩
    · intro x hx y hy hxy
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj hxy
      apply hinj
      rw [he _ hx,he _ hy,h₁,h₂]
  have ht : T.card ≤ P^3*R/m * (80*m^3) := by
    unfold T
    rw [card_product,Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.mul_le_mul_left _ (shell_bound hm)
  have h80 : 80 ≤ P^2 := (show 80 ≤ 16^2 by decide).trans (Nat.pow_le_pow_left p.base 2)
  calc
    _ ≤ P^3*R/m * (80*m^3) := hcard.trans ht
    _ = 80 * (P^3*R/m * m) * m^2 := by ring
    _ ≤ P^2 * (P^3*R) * m^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul h80 (Nat.div_mul_le_self _ _))
    _ = _ := by ring

private lemma hyperplane_scaled (p : Budget P R) {S : Finset Point} {u : Point} {c : ℤ}
    (hs : S ⊆ cube R) (hu : VecSize P R 3 1 u) (ht : ∀ x ∈ S, lin u x = c)
    (hm : 0 < m) (hg : 0 < g) (hp : Primitive w) (hi : |w i| = (m : ℤ))
    (he : u = (g : ℤ) • w) : m * S.card ≤ P^15 * R^3 := by
  have hmg := factor_size hu hi he
  have hm' : m ≤ P^3 * R := (Nat.le_mul_of_pos_left m hg).trans hmg
  have hc : R + m ≤ P^4*R := by
    have hr := Nat.le_mul_of_pos_left R (pow_pos p.pos 3)
    rw [pow_succ' P 3,mul_assoc]
    exact le_trans (by omega : R+m ≤ 2*(P^3*R)) (Nat.mul_le_mul_right _ p.two)
  have hwin : (window (R+m)).card ≤ P^5*R := by
    refine le_trans (card_le_card ?_) (p.window_bound 4)
    intro x hx
    exact mem_window.mpr ((mem_window.mp hx).trans (by exact_mod_cast hc))
  have heq (x : Point) (hx : x ∈ S) : lin w x = c / g := by
    have hx' := ht x hx
    rw [he,lin_smul_left] at hx'
    rw [← hx',Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hg.ne')]
  refine (hyperplane_count hm hp hi hs heq).trans ((Nat.pow_le_pow_left hwin 3).trans ?_)
  rw [mul_pow,← pow_mul]

/-- High-multiplicity hyperplanes can be confined to a family with a
small aggregate second moment. -/
theorem normal_counts (p : Budget P R) (S : Point → Finset Point)
    {h : Point → Point} {c : Point → ℤ} (hinj : Injective h)
    (hn : ∀ y ∈ Y, h y ≠ 0) (hb : ∀ y ∈ Y, VecSize P R 3 1 (h y))
    (hs : ∀ y ∈ Y, S y ⊆ cube R) (heq : ∀ y ∈ Y, ∀ x ∈ S y, lin (h y) x = c y) :
    ∃ W : Finset Point, W ⊆ Y ∧
      (∀ y ∈ Y, y ∉ W → (S y).card^2 ≤ P^30 * R^5) ∧
      (∑ y ∈ W, (S y).card^2) ≤ P^35 * R^7 * R.sqrt := by
  classical
  choose! m g w i hm hg hw hi he hp using fun y hy => normal_factor (hn y hy)
  have hcount (y : Point) (hy : y ∈ Y) :
      (m y)^2 * (S y).card^2 ≤ P^30 * R^6 := by
    have hc := hyperplane_scaled p (hs y hy) (hb y hy) (heq y hy)
      (hm y hy) (hg y hy) (hp y hy) (hi y hy) (he y hy)
    rw [← mul_pow]
    exact (Nat.pow_le_pow_left hc 2).trans (by rw [mul_pow,← pow_mul,← pow_mul])
  let W := Y.filter fun y => m y ≤ R.sqrt
  refine ⟨W,filter_subset _ _,?_,?_⟩
  · intro y hy hny
    have hl : R.sqrt < m y := lt_of_not_ge (fun h => hny (mem_filter.mpr ⟨hy,h⟩))
    have hr : R ≤ (m y)^2 := (Nat.sqrt_lt'.mp hl).le
    apply Nat.le_of_mul_le_mul_left _ p.posR
    exact le_trans (Nat.mul_le_mul_right _ hr) ((hcount y hy).trans (by ring_nf; exact le_rfl))
  · have hsum (k : ℕ) (hk : k ∈ Icc 1 R.sqrt) :
        (∑ y ∈ W with m y = k, (S y).card^2) ≤ P^35 * R^7 := by
      let Z := W.filter fun y => m y = k
      have hZ : Z ⊆ Y := fun y hy => (mem_filter.mp (mem_filter.mp hy).1).1
      have hz' (y : Point) (hy : y ∈ Z) : m y = k := (mem_filter.mp hy).2
      have hk₀ : 0 < k := (mem_Icc.mp hk).1
      have hzc : Z.card ≤ P^5 * R * k^2 := by
        apply normal_multiplicity p hinj hk₀ (g := g) (w := w)
          (fun y hy => hg y (hZ hy)) _ _ (fun y hy => he y (hZ hy))
        · intro y hy
          rw [← hz' y hy]
          exact factor_size (hb y (hZ hy)) (hi y (hZ hy)) (he y (hZ hy))
        · intro y hy
          rw [← hz' y hy]
          exact shell_mem (hm y (hZ hy)) (hw y (hZ hy)) (hi y (hZ hy))
      apply Nat.le_of_mul_le_mul_left _ (pow_pos hk₀ 2)
      calc
        _ = ∑ y ∈ Z, k^2 * (S y).card^2 := Finset.mul_sum _ _ _
        _ ≤ ∑ _ ∈ Z, P^30 * R^6 := sum_le_sum (fun y hy => by
          rw [← hz' y hy]; exact hcount y (hZ hy))
        _ = Z.card * (P^30 * R^6) := by simp
        _ ≤ P^5 * R * k^2 * (P^30 * R^6) := Nat.mul_le_mul_right _ hzc
        _ = _ := by ring
    have hmap (y : Point) (hy : y ∈ W) : m y ∈ Icc 1 R.sqrt :=
      mem_Icc.mpr ⟨hm _ (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
    rw [← sum_fiberwise_of_maps_to hmap]
    exact (sum_le_sum hsum).trans (by simp [Nat.card_Icc,mul_comm])

end Odd4.Geometry
