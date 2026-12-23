module

public import Odd4.Low.ExactOrder

/-!
# Regrouping by exact order and by the power of two

At order `s` each contribution has the same vector of input values
`z : Exact s → ℂ`. Fix a power of two `u` and an odd number `v` with
`s ∣ u*v`. The CRT decomposition at modulus `u*v` works for all further
odd lifts, so that the two estimates for `liftRow` apply.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset Odd4.Finite ZMod

variable {s u v d : ℕ} [NeZero s] [NeZero u] [NeZero v] [NeZero d]

theorem joinNum_surjective (h : u.Coprime v) (z : ZMod (u * v)) :
    ∃ x : ZMod u, ∃ y : ZMod v, joinNum x y = z := by
  let e := chineseRemainder h
  refine ⟨(v : ZMod u)⁻¹ * (e z).1, (u : ZMod v)⁻¹ * (e z).2, e.injective ?_⟩
  simp only [joinNum, map_add, map_mul, map_natCast]
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.fst_mul, Prod.fst_natCast, natCast_zmod_val,
      natCast_self, zero_mul, add_zero]
    rw [← mul_assoc, mul_inv_of_unit _ ((isUnit_iff_coprime v u).mpr h.symm), one_mul]
  · simp only [Prod.snd_add, Prod.snd_mul, Prod.snd_natCast, natCast_zmod_val,
      natCast_self, zero_mul, zero_add]
    rw [← mul_assoc, mul_inv_of_unit _ ((isUnit_iff_coprime u v).mpr h), one_mul]

theorem joinVec_surjective (h : u.Coprime v) (b : Vec (u * v)) :
    ∃ a : Vec u, ∃ c : Vec v, joinVec a c = b := by
  choose a c he using fun i => joinNum_surjective h (b i)
  exact ⟨a, c, funext he⟩

theorem std_join (h : u.Coprime v) (a : ZMod u) (b : ZMod v) :
    stdAddChar (joinNum a b) = stdAddChar a * stdAddChar b := by
  simpa only [mul_one, map_one, Prod.fst_one, Prod.snd_one] using std_join_mul h a b 1

theorem std_liftVec (d : ℕ) [NeZero d] (b : Vec v) (i : Fin 4) :
    stdAddChar (liftVec d b i) = stdAddChar (b i) := by
  rw [liftVec_apply, std_scale (m := v) rfl, map_natCast (castHom _ (ZMod v)), natCast_zmod_val]

theorem exists_order_split (hv : Odd v) (k : ℕ) (hs : s ∣ 2 ^ k * v) :
    ∃ a : Exact s → Vec (2 ^ k), ∃ b : Exact s → Vec v,
      ∀ d : ℕ, ∀ [NeZero d], Odd d → ∀ γ : Exact s,
        stretch (2 ^ k * (v * d)) γ.val = joinVec (a γ) (liftVec d (b γ)) := by
  have hcop := (Nat.coprime_two_left.mpr hv).pow_left k
  choose a b hab using fun γ : Exact s =>
    joinVec_surjective hcop (stretch (2 ^ k * v) γ.val)
  refine ⟨a, b, ?_⟩
  intro d _ hd γ
  have hsd : s ∣ 2 ^ k * (v * d) := by
    rw [← Nat.mul_assoc]
    exact hs.trans (Nat.dvd_mul_right _ _)
  funext i
  apply ZMod.injective_stdAddChar
  rw [std_stretch hsd, ← std_stretch hs, ← hab]
  change stdAddChar (joinNum (a γ i) (b γ i)) =
    stdAddChar (joinNum (a γ i) (liftVec d (b γ) i))
  rw [std_join hcop, std_join (two_pow_lifts_coprime k hv hd), std_liftVec]

/-- Row at denominator `q`; used only when `s ∣ q`. -/
def denomRow (z : Exact s → ℂ) (n q : ℕ) : ℂ :=
  if hq : q = 0 then 0 else
    have : NeZero q := ⟨hq⟩
    ∑ γ : Exact s, C (n : ZMod q) (stretch q γ.val) * z γ

theorem denomRow_lift (hv : Odd v) (k : ℕ) (hs : s ∣ 2 ^ k * v) :
    ∃ a : Exact s → Vec (2 ^ k), ∃ b : Exact s → Vec v,
      ∀ (z : Exact s → ℂ) (n d : ℕ), Odd d →
        denomRow z n (2 ^ k * (v * d)) = liftRow a b z n d := by
  obtain ⟨a, b, h⟩ := exists_order_split hv k hs
  refine ⟨a, b, fun z n d hd => ?_⟩
  have hd₀ : d ≠ 0 := by obtain ⟨j, hj⟩ := hd; omega
  have : NeZero d := ⟨hd₀⟩
  rw [denomRow, dite_eq_right (NeZero.ne (2 ^ k * (v * d))), liftRow, dite_eq_right hd₀]
  simp only [h d hd]

def orderRows (z : Exact s → ℂ) (n D : ℕ) : ℂ :=
  ∑ q ∈ Icc 1 D with s ∣ q, denomRow z n q

variable {N : ℕ} [NeZero N]

def values (s : ℕ) [NeZero s] (R : ℕ) (t : ℤ) (f : Vec N → ℂ) (x : Vec N) :
    Exact s → ℂ := fun γ => waveOn R t (frequency γ.val) f x

def byOrder (s q R : ℕ) (t : ℤ) (n : ℕ) (f : Vec N → ℂ) (x : Vec N) : ℂ :=
  if hs : s = 0 then 0 else
    have : NeZero s := ⟨hs⟩
    denomRow (values s R t f x) n q

def orderOn (s R D : ℕ) (t : ℤ) (n : ℕ) (f : Vec N → ℂ) (x : Vec N) : ℂ :=
  ∑ q ∈ Icc 1 D with s ∣ q, byOrder s q R t n f x

theorem orderOn_eq (s : ℕ) [NeZero s] (R D : ℕ) (t : ℤ)
    (n : ℕ) (f : Vec N → ℂ) (x : Vec N) :
    orderOn s R D t n f x = orderRows (values s R t f x) n D := by
  simp only [orderOn, orderRows, byOrder, dite_eq_right (NeZero.ne s)]

theorem qOn_orders (R q : ℕ) [NeZero q] (t : ℤ) (n : ℕ) (f : Vec N → ℂ) (x : Vec N) :
    qOn R q t n f x = ∑ s ∈ q.divisors, byOrder s q R t n f x := by
  have hmap (b : Vec q) (_ : b ∈ univ) : addOrderOf b ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨order_dvd b, NeZero.ne q⟩
  rw [qOn_sum, ← sum_fiberwise_of_maps_to hmap]
  refine sum_congr rfl fun s hs => ?_
  have : NeZero s := ⟨(Nat.pos_of_mem_divisors hs).ne'⟩
  have h := Nat.dvd_of_mem_divisors hs
  rw [exact_sum h, byOrder, dite_eq_right (NeZero.ne s), denomRow,
    dite_eq_right (NeZero.ne q)]
  simp only [frequency_stretch h, values]

theorem sum_qOn_orders (R D : ℕ) (t : ℤ) (n : ℕ) (f : Vec N → ℂ) (x : Vec N) :
    ∑ q ∈ Icc 1 D, qOn R q t n f x =
      ∑ s ∈ Icc 1 D, orderOn s R D t n f x := by
  simp only [orderOn, sum_filter]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨hq₁, hq₂⟩ := mem_Icc.mp hq
  have : NeZero q := ⟨by omega⟩
  have he : q.divisors = (Icc 1 D).filter fun s => s ∣ q := by
    ext s
    rw [mem_filter, mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_mem_divisors h,
      (Nat.le_of_dvd hq₁ (Nat.dvd_of_mem_divisors h)).trans hq₂⟩, Nat.dvd_of_mem_divisors h⟩,
      fun h => Nat.mem_divisors.mpr ⟨h.2, NeZero.ne q⟩⟩
  rw [qOn_orders, he, sum_filter]

theorem principal_order_sum (W : Weights) (R n : ℕ) (f : Vec N → ℂ) (x : Vec N) :
    principal W R n f x = scaleCoeff R n * W.c R * ∑ t ∈ freq R,
      phase R t (-(n : ℤ)) *
        ∑ s ∈ Icc 1 (active R t), orderOn s R (active R t) t n f x := by
  simp only [principal, sum_qOn_orders]

end Odd4.Low
