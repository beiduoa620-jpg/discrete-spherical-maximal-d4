module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Primitive solutions of a positive binary equation

Fix one primitive solution `r=(a,b)` of `a²+D*b²=N`. To each solution
`x=(u,v)` associate `d=gcd(N,a*v-b*u)`, and put `e=N/d`. Then
`d ∣ a*v-b*u` and `e ∣ a*v+b*u`. If `g=gcd(d,e)`, these divisibilities
give `g² ∣ 4D`. Within a fixed divisor class the determinant of two
solutions, multiplied by `g`, is a multiple of `N` of size at most `2N`.
The determinant and the sign of the scalar product identify a solution,
so there are at most ten solutions in a class.

This argument applies directly to arbitrary positive `D`, including
nonsquarefree integers.
-/

@[expose] public section

namespace Odd4.Geometry.Binary

open Finset

abbrev Pair := ℤ × ℤ

def form (D : ℤ) (x : Pair) : ℤ := x.1^2 + D*x.2^2

def cross (x y : Pair) : ℤ := x.1*y.2 - x.2*y.1

def plus (x y : Pair) : ℤ := x.1*y.2 + x.2*y.1

def dot (D : ℤ) (x y : Pair) : ℤ := x.1*y.1 + D*x.2*y.2

def label (N : ℤ) (r x : Pair) : ℕ := Int.gcd N (cross r x)

variable {D N d e : ℤ} {r x y : Pair}

theorem norm_identity (D : ℤ) (x y : Pair) :
    dot D x y ^ 2 + D * cross x y ^ 2 = form D x * form D y := by
  unfold dot cross form
  ring

private lemma coprime_second (hr : form D r = N) (hpr : IsCoprime r.1 r.2) :
    IsCoprime N r.2 := by
  rw [← hr,form,pow_two r.2,← mul_assoc]
  exact hpr.pow_left.add_mul_right_left _

private lemma plus_divisible (hN : 0 < N) (hr : form D r = N) (hx : form D x = N)
    (hd : d = (label N r x : ℤ)) (he : d * e = N) : e ∣ plus r x := by
  have hdiv : N ∣ cross r x * plus r x := by
    refine ⟨x.2^2-r.2^2,?_⟩
    unfold cross plus
    unfold form at hr hx
    linear_combination x.2^2 * hr - r.2^2 * hx
  have hd₀ : d ≠ 0 := left_ne_zero_of_mul (he.trans_ne hN.ne')
  apply (mul_dvd_mul_iff_left hd₀).mp
  rw [he,hd,label,Int.gcd_eq_gcd_ab,add_mul]
  refine dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) ?_
  rw [mul_right_comm]
  exact hdiv.mul_right _

private lemma gcd_square_dvd (hr : form D r = N) (hx : form D x = N)
    (hpr : IsCoprime r.1 r.2) (hpx : IsCoprime x.1 x.2)
    (he : d * e = N) (hdx : d ∣ cross r x) (hex : e ∣ plus r x) :
    (Int.gcd d e : ℤ)^2 ∣ 4 * D := by
  let g : ℤ := Int.gcd d e
  have hgd : g ∣ d := Int.gcd_dvd_left _ _
  have hge : g ∣ e := Int.gcd_dvd_right _ _
  have hgn : g^2 ∣ N := by rw [← he,pow_two]; exact mul_dvd_mul hgd hge
  have hga : g ∣ 2 * r.1 * x.2 := by
    rw [show 2 * r.1 * x.2 = cross r x + plus r x by unfold cross plus; ring]
    exact dvd_add (hgd.trans hdx) (hge.trans hex)
  have hc : IsCoprime (g^2) (r.2^2 * x.2^2) :=
    IsCoprime.of_isCoprime_of_dvd_left
      ((coprime_second hr hpr).pow_right.mul_right (coprime_second hx hpx).pow_right) hgn
  apply hc.dvd_of_dvd_mul_right
  rw [show 4 * D * (r.2^2 * x.2^2) = N * (4*x.2^2) - (2*r.1*x.2)^2 by
    rw [← hr,form]; ring]
  exact dvd_sub (hgn.mul_right _) (pow_dvd_pow_of_dvd hga 2)

private lemma gcd_cross_dvd (hr : form D r = N) (hpr : IsCoprime r.1 r.2)
    (he : d * e = N) (hdx : d ∣ cross r x) (hex : e ∣ plus r x)
    (hdy : d ∣ cross r y) (hey : e ∣ plus r y) :
    N ∣ (Int.gcd d e : ℤ) * cross x y := by
  have hd : d ∣ r.2 * cross x y := by
    rw [show r.2 * cross x y = cross r y * x.2 - cross r x * y.2 by unfold cross; ring]
    exact dvd_sub (hdy.mul_right _) (hdx.mul_right _)
  have he' : e ∣ r.2 * cross x y := by
    rw [show r.2 * cross x y = plus r x * y.2 - plus r y * x.2 by unfold cross plus; ring]
    exact dvd_sub (hex.mul_right _) (hey.mul_right _)
  apply (coprime_second hr hpr).dvd_of_dvd_mul_left
  rw [mul_left_comm,Int.gcd_eq_gcd_ab,add_mul,← he]
  rw [mul_right_comm d,mul_right_comm e]
  refine dvd_add ((mul_dvd_mul_left d he').mul_right _) ?_
  rw [mul_comm d e]
  exact (mul_dvd_mul_left e hd).mul_right _

private lemma cross_bound (hD : 0 < D) (hN : 0 < N)
    (hx : form D x = N) (hy : form D y = N) {g : ℤ} (hg : g^2 ∣ 4*D)
    {k : ℤ} (hk : g * cross x y = N*k) : |k| ≤ 2 := by
  have hg' := Int.le_of_dvd (by positivity : 0 < 4*D) hg
  have he := norm_identity D x y
  rw [hx,hy] at he
  have hsq : k^2 ≤ (2 : ℤ)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < N^2 by positivity)
    calc
      _ = (g * cross x y)^2 := by rw [hk,mul_pow]
      _ ≤ 4*D * cross x y ^ 2 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hg' (sq_nonneg _)
      _ ≤ _ := by nlinarith [sq_nonneg (dot D x y)]
  simpa using sq_le_sq.mp hsq

private lemma eq_of_cross_dot (hx : form D x = N) (hN : 0 < N)
    {z : Pair} (hc : cross x y = cross x z) (hd : dot D x y = dot D x z) : y = z := by
  have hx₀ : form D x ≠ 0 := hx.trans_ne hN.ne'
  apply Prod.ext <;> apply mul_left_cancel₀ hx₀ <;> unfold form
  · unfold dot at hd
    unfold cross at hc
    linear_combination x.1 * hd - D*x.2 * hc
  · unfold dot at hd
    unfold cross at hc
    linear_combination x.2 * hd + x.1 * hc

private lemma class_bound {S : Finset Pair} (hD : 0 < D) (hN : 0 < N)
    (hr : form D r = N) (hpr : IsCoprime r.1 r.2)
    (hsol : ∀ y ∈ S, form D y = N) (hprim : ∀ y ∈ S, IsCoprime y.1 y.2)
    (hl : ∀ y ∈ S, d = (label N r y : ℤ)) : S.card ≤ 10 := by
  by_cases hn : S.Nonempty
  · obtain ⟨x,hx⟩ := hn
    let e := N / d
    let g : ℤ := Int.gcd d e
    have hd : d ∣ N := by rw [hl _ hx]; exact Int.gcd_dvd_left _ _
    have he : d * e = N := Int.mul_ediv_cancel' hd
    have hd₀ : d ≠ 0 := left_ne_zero_of_mul (he.trans_ne hN.ne')
    have hg₀ : g ≠ 0 := Int.natCast_ne_zero.mpr (Int.gcd_pos_of_ne_zero_left e hd₀).ne'
    have hcross (y : Pair) (hy : y ∈ S) : d ∣ cross r y := by
      rw [hl _ hy]
      exact Int.gcd_dvd_right _ _
    have hplus (y : Pair) (hy : y ∈ S) : e ∣ plus r y :=
      plus_divisible hN hr (hsol _ hy) (hl _ hy) he
    have hg : g^2 ∣ 4*D := gcd_square_dvd hr (hsol _ hx) hpr (hprim _ hx)
      he (hcross _ hx) (hplus _ hx)
    let k (y : Pair) := (g * cross x y) / N
    have hk (y : Pair) (hy : y ∈ S) : g * cross x y = N * k y :=
      (Int.mul_ediv_cancel' (gcd_cross_dvd hr hpr he (hcross _ hx) (hplus _ hx)
         (hcross _ hy) (hplus _ hy))).symm
    let tag (y : Pair) : ℤ × ℤ := (k y, if 0 ≤ dot D x y then 1 else 0)
    let T := Icc (-2 : ℤ) 2 ×ˢ Icc (0 : ℤ) 1
    have ht : T.card = 10 := by unfold T; rw [card_product, Int.card_Icc, Int.card_Icc]; decide
    rw [← ht]
    apply card_le_card_of_injOn tag
    · intro y hy
      have hky := cross_bound hD hN (hsol _ hx) (hsol _ hy) hg (hk _ hy)
      refine mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp hky),mem_Icc.mpr ?_⟩
      dsimp [tag]
      split <;> omega
    · intro y hy z hz heq
      obtain ⟨hk',hsgn⟩ := Prod.mk.inj heq
      have hcr : cross x y = cross x z := by
        apply mul_left_cancel₀ hg₀
        rw [hk _ hy, hk _ hz, hk']
      have hsq : dot D x y ^ 2 = dot D x z ^ 2 := by
        have h₁ := norm_identity D x y
        have h₂ := norm_identity D x z
        rw [hsol _ hy,hcr] at h₁
        rw [hsol _ hz] at h₂
        exact add_right_cancel (h₁.trans h₂.symm)
      apply eq_of_cross_dot (hsol _ hx) hN hcr
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact h
      · split at hsgn <;> split at hsgn <;> omega
  · simp [not_nonempty_iff_eq_empty.mp hn]

/-- Primitive solutions have at most ten representatives for each
divisor of the represented integer. -/
theorem primitive_count {S : Finset Pair} (hD : 0 < D) (hN : 0 < N)
    (hsol : ∀ x ∈ S, form D x = N) (hprim : ∀ x ∈ S, IsCoprime x.1 x.2) :
    S.card ≤ 10 * N.natAbs.divisors.card := by
  by_cases hn : S.Nonempty
  · obtain ⟨r,hr⟩ := hn
    have hmap (y : Pair) (_ : y ∈ S) : label N r y ∈ N.natAbs.divisors :=
      Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp (Int.gcd_dvd_left _ _),
        Int.natAbs_ne_zero.mpr hN.ne'⟩
    apply card_le_mul_card_image_of_maps_to hmap
    intro d _
    exact class_bound (d := d) hD hN (hsol _ hr) (hprim _ hr)
      (fun x hx => hsol _ (mem_filter.mp hx).1) (fun x hx => hprim _ (mem_filter.mp hx).1)
      (fun x hx => congrArg Nat.cast (mem_filter.mp hx).2.symm)
  · simp [not_nonempty_iff_eq_empty.mp hn]

end Odd4.Geometry.Binary
