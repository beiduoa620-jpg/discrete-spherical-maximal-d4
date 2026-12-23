module

public import Odd4.Low.Comparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Reduction to the exact denominator of a rational vector

The order of the numerator vector in `(ZMod q)^4` is the exact denominator
of its image in the torus. The map `stretch q` is injective when the old
denominator divides `q`, preserves the order, and preserves the canonical
real representative of the rational frequency.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset Odd4.Finite ZMod

abbrev Exact (s : ℕ) := {b : Vec s // addOrderOf b = s}

variable {q s : ℕ} [NeZero q] [NeZero s]

omit [NeZero q] in
theorem order_dvd (b : Vec q) : addOrderOf b ∣ q :=
  addOrderOf_dvd_of_nsmul_eq_zero (ZModModule.char_nsmul_eq_zero q b)

theorem exact_primitive (ξ : RealVec) (b : Exact s) : Primitive (centered ξ b.val) := by
  intro m hm
  change (s : ℤ) ∣ m
  rw [← b.property, addOrderOf_dvd_iff_zsmul_eq_zero]
  funext i
  rw [Pi.smul_apply, zsmul_eq_mul, ← centered_mod ξ b.val i, ← Int.cast_mul, Pi.zero_apply,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hm i

theorem exact_card_le (s : ℕ) [NeZero s] : Fintype.card (Exact s) ≤ s ^ 4 := by
  rw [← card_vec s]
  exact Fintype.card_le_of_injective _ Subtype.val_injective

def stretch (q : ℕ) (b : Vec s) : Vec q := fun i =>
  ((q / s * (b i).val : ℕ) : ZMod q)

theorem stretch_val (h : s ∣ q) (b : Vec s) (i : Fin 4) :
    (stretch q b i).val = q / s * (b i).val := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hd : 0 < q / s :=
    Nat.div_pos (Nat.le_of_dvd hq h) (Nat.pos_of_ne_zero (NeZero.ne s))
  apply ZMod.val_cast_of_lt
  exact (Nat.mul_lt_mul_of_pos_left (b i).val_lt hd).trans_eq (Nat.div_mul_cancel h)

theorem stretch_inj (h : s ∣ q) : Function.Injective (stretch (s := s) q) := by
  intro b c he
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hd : 0 < q / s :=
    Nat.div_pos (Nat.le_of_dvd hq h) (Nat.pos_of_ne_zero (NeZero.ne s))
  funext i
  apply ZMod.val_injective s
  exact Nat.eq_of_mul_eq_mul_left hd (by rw [← stretch_val h, ← stretch_val h, he])

theorem frequency_stretch (h : s ∣ q) (b : Vec s) :
    frequency (stretch q b) = frequency b := by
  have hs : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  funext i
  simp only [frequency, stretch_val h, Nat.cast_mul, Nat.cast_div h hs]
  field_simp

theorem std_stretch (h : s ∣ q) (b : Vec s) (i : Fin 4) :
    stdAddChar (stretch q b i) = stdAddChar (b i) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have : NeZero (q / s) :=
    ⟨(Nat.div_pos (Nat.le_of_dvd hq h) (Nat.pos_of_ne_zero (NeZero.ne s))).ne'⟩
  rw [stretch, Nat.cast_mul, std_scale (Nat.mul_div_cancel' h).symm]
  rw [map_natCast (castHom _ (ZMod s)), natCast_zmod_val]

theorem stretch_order (h : s ∣ q) (b : Vec s) :
    addOrderOf (stretch q b) = addOrderOf b := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hd : 0 < q / s :=
    Nat.div_pos (Nat.le_of_dvd hq h) (Nat.pos_of_ne_zero (NeZero.ne s))
  have he (n : ℕ) : addOrderOf (stretch q b) ∣ n ↔ addOrderOf b ∣ n := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, addOrderOf_dvd_iff_nsmul_eq_zero,
      funext_iff, funext_iff]
    refine forall_congr' fun i => ?_
    rw [Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul, Pi.zero_apply,
      Pi.zero_apply, stretch, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff,
      ← natCast_zmod_val (b i), ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    rw [natCast_zmod_val]
    rw [mul_left_comm n (q / s)]
    exact (show q ∣ q / s * (n * (b i).val) ↔ s ∣ n * (b i).val by
      simpa only [Nat.div_mul_cancel h] using
        (Nat.mul_dvd_mul_iff_left hd (b := s) (c := n * (b i).val)))
  exact Nat.dvd_antisymm ((he _).mpr dvd_rfl) ((he _).mp dvd_rfl)

theorem exists_stretch (b : Vec q) (hb : addOrderOf b = s) :
    ∃ a : Exact s, stretch q a.val = b := by
  have h : s ∣ q := hb ▸ order_dvd b
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hs : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have hd : 0 < q / s := Nat.div_pos (Nat.le_of_dvd hq h) hs
  have hz : s • b = 0 := by rw [← hb]; exact addOrderOf_nsmul_eq_zero b
  have hdiv (i : Fin 4) : q / s ∣ (b i).val := by
    have hi := congrFun hz i
    rw [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply, ← natCast_zmod_val (b i),
      ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hi
    apply (Nat.mul_dvd_mul_iff_left hs).mp
    rw [Nat.mul_div_cancel' h]
    exact hi
  let a : Vec s := fun i => (((b i).val / (q / s) : ℕ) : ZMod s)
  have he : stretch q a = b := by
    funext i
    apply ZMod.val_injective q
    have hl : (b i).val / (q / s) < s := by
      rw [Nat.div_lt_iff_lt_mul hd, Nat.mul_div_cancel' h]
      exact (b i).val_lt
    rw [stretch_val h, show (a i).val = (b i).val / (q / s) from val_cast_of_lt hl,
      Nat.mul_div_cancel' (hdiv i)]
  exact ⟨⟨a, by rw [← stretch_order h a, he, hb]⟩, he⟩

theorem exact_sum (h : s ∣ q) (F : Vec q → ℂ) :
    (∑ b : Vec q with addOrderOf b = s, F b) =
      ∑ a : Exact s, F (stretch q a.val) := by
  symm
  refine sum_bij (fun a _ => stretch q a.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a _
    exact mem_filter.mpr ⟨mem_univ _, (stretch_order h a.val).trans a.property⟩
  · exact fun _ _ _ _ he => Subtype.ext (stretch_inj h he)
  · intro b hb
    obtain ⟨a, ha⟩ := exists_stretch b (mem_filter.mp hb).2
    exact ⟨a, mem_univ _, ha⟩

end Odd4.Low
