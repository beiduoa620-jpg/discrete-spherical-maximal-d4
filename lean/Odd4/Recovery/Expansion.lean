module

public import Odd4.Recovery.Coefficients

/-!
# Extracting a common quadratic, one coordinate at a time

Maintain `d*f(x) = xᵀ A(x) x + l(x)·x + c(x)`. The already processed
coordinates no longer occur in the coefficient functions. On every
remaining coordinate line these functions agree with quadratics, with
bounds of orders `1`, `R` and `R²`, respectively. Interpolating all the
coefficient functions at the same three nearby nodes permits the next
coordinate to be extracted with a common small denominator. The bounds
from separated nodes ensure that the total degree stays at most two.
-/

@[expose] public section

namespace Odd4.Recovery

open Finset Function

/-- A partial expansion of `d*f`, with the variables in `J` extracted
explicitly. The coefficients can still depend on coordinates outside `J`. -/
def Expansion (B R : ℕ) (S : Finset Point) (J : Finset (Fin 4))
    (f : Point → ℤ) : Prop :=
  ∃ (d : ℤ) (A : Fin 4 → Fin 4 → Point → ℤ) (l : Fin 4 → Point → ℤ) (c : Point → ℤ),
    d ≠ 0 ∧ |d| ≤ (B : ℤ) ∧
    (∀ k j, Coeff B R 0 S J (A k j)) ∧ (∀ k, Coeff B R 1 S J (l k)) ∧ Coeff B R 2 S J c ∧
    ∀ x ∈ S, d * f x = quad (fun k j => A k j x) (fun k => l k x) (c x) x

/-- A quadratic with constant coefficients. The quadratic coefficient
matrix will be symmetrized when returning to the original coordinates. -/
def IntegralQuad (B R : ℕ) (S : Finset Point) (f : Point → ℤ) : Prop :=
  ∃ (d : ℤ) (A : Fin 4 → Point) (l : Point) (c : ℤ),
    d ≠ 0 ∧ |d| ≤ (B : ℤ) ∧
    (∀ k j, Size B R 1 0 (A k j)) ∧ (∀ k, Size B R 1 1 (l k)) ∧ Size B R 1 2 c ∧
    ∀ x ∈ S, d * f x = quad A l c x

namespace Expansion

variable {B R : ℕ} {S : Finset Point} {J : Finset (Fin 4)} {f : Point → ℤ}

theorem start (hB : 1 ≤ B) (h : Separate S f) (hf : ∀ x ∈ S, Size B R 1 2 (f x)) :
    Expansion B R S ∅ f := by
  refine ⟨1,fun _ _ _ => 0,fun _ _ => 0,f,one_ne_zero,?_,
    fun _ _ => Coeff.zero _ _ _ _ _,fun _ => Coeff.zero _ _ _ _ _,
    ⟨⟨h,by simp⟩,hf⟩, ?_⟩
  · rw [abs_one]
    exact_mod_cast hB
  · intro x _
    simp [quad]

/-- Assemble the new matrix, linear part and constant after replacing
each coefficient by its interpolation formula in coordinate `i`. -/
private lemma collect (i : Fin 4) (x : Point) (d : ℤ) (A A₀ : Fin 4 → Point)
    (l l₀ l₁ : Point) (c c₀ c₁ c₂ : ℤ)
    (ha : ∀ k j, d * A k j = A₀ k j)
    (hl : ∀ k, d * l k = l₁ k * x i + l₀ k)
    (hc : d * c = c₂ * (x i)^2 + c₁ * x i + c₀) :
    d * quad A l c x =
      quad (fun k j => A₀ k j + (if j = i then l₁ k else 0) +
        (if j = i then if k = i then c₂ else 0 else 0))
        (fun k => l₀ k + (if k = i then c₁ else 0)) c₀ x := by
  have hA : d * (∑ k, ∑ j, A k j * x k * x j) = ∑ k, ∑ j, A₀ k j * x k * x j := by
    simp only [Finset.mul_sum, ← mul_assoc, ha]
  have hL : d * (∑ k, l k * x k) = (∑ k, l₁ k * x k * x i) + ∑ k, l₀ k * x k := by
    rw [Finset.mul_sum, ← sum_add_distrib]
    refine sum_congr rfl (fun k _ => ?_)
    rw [← mul_assoc, hl]
    ring
  unfold quad
  rw [mul_add,mul_add,hA,hL,hc]
  simp only [add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  ring

private lemma next_bound (hB : 8 ≤ B) :
    (B^8)^29 + (B^8)^29 + (B^8)^29 ≤ B^1000 := by
  rw [← pow_mul]
  calc
    _ = 3 * B^(8*29) := by omega
    _ ≤ B * B^(8*29) := Nat.mul_le_mul_right _ (by omega)
    _ = B^(8*29+1) := (pow_succ' _ _).symm
    _ ≤ B^1000 := pow_le_loss (by omega) (by decide)

/-- Interpolate simultaneously in the new variable, paying a fixed
power of `B` in the denominator, coefficient bounds and retained density. -/
theorem next (hB : 8 ≤ B) (hR : B^240 ≤ R) (hwin : S ⊆ cube (B*R))
    (hd : R^4 ≤ B * S.card) (h : Expansion B R S J f) (i : Fin 4) :
    ∃ T : Finset Point, T ⊆ S ∧ R^4 ≤ B^1000 * T.card ∧
      Expansion (B^1000) R T (insert i J) f := by
  obtain ⟨T,p,hcard,hdis,hs⟩ := Sample.exists_nodes hB hR hwin hd i
  obtain ⟨d,A,l,c,hd₀,hdb,hA,hl,hc,he⟩ := h
  have hb : B ≤ B^8 := by simpa using pow_le_loss (by omega : 1 ≤ B) (by decide : 1 ≤ 8)
  choose A₀ hA₀ hAeq using fun k j => hs.degree_zero ((hA k j).enlarge hb)
  choose l₀ l₁ hl₀ hl₁ hleq using fun k => hs.degree_one ((hl k).enlarge hb)
  obtain ⟨c₀,c₁,c₂,hc₀,hc₁,hc₂,hceq⟩ := hs.degree_two (hc.enlarge hb)
  have hb' := next_bound hB
  refine ⟨T,hs.subset,?_,p.den*d,
    fun k j x => A₀ k j x + (if j = i then l₁ k x else 0) +
      (if j = i then if k = i then c₂ x else 0 else 0),
    fun k x => l₀ k x + (if k = i then c₁ x else 0), c₀,
    mul_ne_zero (Nodes.den_ne_zero hdis) hd₀,?_,?_,?_,hc₀.enlarge (by omega),?_⟩
  · calc
      _ ≤ B * (B^113 * T.card) := hd.trans (Nat.mul_le_mul_left _ hcard)
      _ = B^(113+1) * T.card := by rw [pow_succ' B 113,mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (pow_le_loss (by omega) (by decide))
  · have hp := Nodes.short_den (R := R) (le_trans (by decide : 2 ≤ 8) hs.base) hs.short
    have hd' : Size B R 1 0 d := by simpa [Size] using hdb
    have hp' : Size B R (8*13) 0 p.den := by
      simpa only [Size, Nat.cast_pow, pow_mul] using hp
    rw [Nat.cast_pow]
    exact ((hp'.mul hd').enlarge (by omega) (by decide : 8*13+1 ≤ 1000)).abs_le
  · intro k j
    exact (((hA₀ k j).add ((hl₁ k).when (j=i))).add
      ((hc₂.when (k=i)).when (j=i))).enlarge hb'
  · intro k
    exact ((hl₀ k).add (hc₁.when (k=i))).enlarge (by omega)
  · intro x hx
    rw [mul_assoc, he x (hs.subset hx)]
    exact collect i x p.den _ (fun k j => A₀ k j x) _ (fun k => l₀ k x) (fun k => l₁ k x)
      _ (c₀ x) (c₁ x) (c₂ x) (fun k j => hAeq k j x hx) (fun k => hleq k x hx) (hceq x hx)

private lemma is_constant (h : Regular S univ f) (x y : Point) : f x = f y := by
  have hxy :
      update (update (update (update x 0 (y 0)) 1 (y 1)) 2 (y 2)) 3 (y 3) = y := by
    funext i
    fin_cases i <;> simp
  have h₁ := congrArg f hxy
  simp only [h.fixed _ (mem_univ _)] at h₁
  exact h₁

/-- When all coordinates have been processed, the coefficient functions
are constant on the whole lattice. Evaluate them at one point of `S`
to read off their size bounds. -/
theorem finish (hs : S.Nonempty) (h : Expansion B R S univ f) : IntegralQuad B R S f := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨d,A,l,c,hd,hdb,hA,hl,hc,he⟩ := h
  refine ⟨d,fun k j => A k j x,fun k => l k x,c x,hd,hdb,
    fun k j => (hA k j).bound _ hx, fun k => (hl k).bound _ hx,hc.bound _ hx,?_⟩
  intro y hy
  have ha : (fun k j => A k j y) = (fun k j => A k j x) :=
    funext fun k => funext fun j => is_constant (hA k j).reg y x
  have hb : (fun k => l k y) = (fun k => l k x) :=
    funext fun k => is_constant (hl k).reg y x
  rw [he y hy,ha,hb,is_constant hc.reg y x]

/-- Recovery from a dense separately quadratic set, with a single
denominator bounded by a power of `B`. -/
theorem recover (hB : 8 ≤ B) (hR : B^(1000^4 * 240) ≤ R)
    (hwin : S ⊆ cube (B*R)) (hd : R^4 ≤ B * S.card)
    (h : Separate S f) (hf : ∀ x ∈ S, Size B R 1 2 (f x)) :
    ∃ W : Finset Point, W ⊆ S ∧ R^4 ≤ B^(1000^4) * W.card ∧
      IntegralQuad (B^(1000^4)) R W f := by
  have hB₁ : 1 ≤ B := by omega
  have hR₁ : 1 ≤ R := loss_le hB₁ (a := 0) (by decide) hR
  have haxes (I : Finset (Fin 4)) :
      ∃ W : Finset Point, W ⊆ S ∧ R^4 ≤ B^(1000^I.card) * W.card ∧
        Expansion (B^(1000^I.card)) R W I f := by
    induction I using Finset.induction_on with
    | empty =>
      refine ⟨S,Subset.refl _,by simpa using hd,?_⟩
      simpa using start hB₁ h hf
    | @insert i I hi ih =>
      obtain ⟨W,hw,hdw,hwq⟩ := ih
      have hp : 1 ≤ 1000^I.card := Nat.one_le_pow _ _ (by decide)
      have hb : B ≤ B^(1000^I.card) := by simpa using pow_le_loss hB₁ hp
      have hi₄ : I.card ≤ 4 := by simpa using card_le_univ I
      have hs : (B^(1000^I.card))^240 ≤ R := by
        rw [← pow_mul]
        apply le_trans _ hR
        exact pow_le_loss hB₁ (Nat.mul_le_mul_right 240
          (Nat.pow_le_pow_right (show 0 < 1000 by decide) hi₄))
      obtain ⟨Z,hz,hdz,hzq⟩ := next (hB.trans hb) hs
        ((hw.trans hwin).trans (cube_mono (Nat.mul_le_mul_right R hb))) hdw hwq i
      rw [card_insert_of_notMem hi,pow_succ 1000 I.card,pow_mul]
      exact ⟨Z,hz.trans hw,hdz,hzq⟩
  obtain ⟨W,hw,hdw,hq⟩ := haxes univ
  simp only [card_univ,Fintype.card_fin] at hdw hq
  exact ⟨W,hw,hdw,finish (nonempty_of_card_bound (pow_pos hR₁ 4) hdw) hq⟩

end Expansion
end Odd4.Recovery
