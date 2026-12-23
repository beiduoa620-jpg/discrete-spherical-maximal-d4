module

public import Odd4.Large.Frequency
public import Odd4.Finite.Slices

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Large

/-!
# Blocks and reduction modulo a denominator

The quotient by `q` labels a block of the box. The residue map is
injective on the block, so a sum there can be read as a sum on a subset
of the finite group. The input function is extended by zero.
-/

open Odd4.Low Odd4.Recovery Odd4.Finite

def residue (q : ℕ) (x : Point) : Vec q := fun i => (x i : ZMod q)

def block (q : ℕ) (x : Point) : Point := fun i => x i / q

theorem residue_sub (q : ℕ) (x y : Point) :
    residue q (x - y) = residue q x - residue q y := by
  ext i
  simp [residue]

theorem residue_quad (q : ℕ) (x : Point) :
    (Q x : ZMod q) = Finite.quad (residue q x) := by
  simp only [Q, Finite.quad, residue, Int.cast_sum, Int.cast_pow]

theorem red_residue {d q : ℕ} (hd : d ∣ q) (x : Point) :
    red d (residue q x) = residue d x := by
  funext i
  exact ZMod.cast_intCast hd (x i)

theorem block_residue_inj {q : ℕ} {x y : Point} (hb : block q x = block q y)
    (hr : residue q x = residue q y) : x = y := by
  funext i
  have hm : x i % q = y i % q :=
    (ZMod.intCast_eq_intCast_iff (x i) (y i) q).mp (congrFun hr i)
  have hd : x i / (q : ℤ) = y i / (q : ℤ) := congrFun hb i
  exact (Int.emod_add_mul_ediv (x i) q).symm.trans (by
    rw [hm, hd, Int.emod_add_mul_ediv])

theorem block_inj (q : ℕ) (E : Finset Point) (a : Point) :
    Set.InjOn (residue q) ↑(E.filter fun x => block q x = a) := by
  intro x hx y hy h
  exact block_residue_inj ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) h

def labels (R : ℕ) : Finset Point := cube (4 * J R ^ 2)

theorem block_mem {R q : ℕ} (hq : smallCut R < q) {y : Point} (hy : y ∈ pad R) :
    block q y ∈ labels R := by
  have hp : 0 < (q : ℤ) := by exact_mod_cast (show 0 < q by omega)
  have h : (R : ℤ) < q * (J R : ℤ) ^ 2 := by exact_mod_cast cut_lt_mul hq
  rw [labels, mem_cube]
  intro i
  have hi := mem_cube.mp (pad_cube R hy) i
  rw [block, Int.le_ediv_iff_mul_le hp, Int.ediv_le_iff_le_mul hp]
  push_cast at hi ⊢
  constructor <;> linarith

theorem labels_card (R : ℕ) : ((labels R).card : ℝ) ≤ 9 ^ 4 * (J R : ℝ) ^ 8 := by
  rw [labels, card_cube]
  push_cast
  have he : 2 * (4 * (J R : ℝ) ^ 2) + 1 ≤ 9 * (J R : ℝ) ^ 2 := by
    linarith [show 1 ≤ (J R : ℝ) ^ 2 from one_le_pow₀ (J_ge_one _)]
  exact (pow_le_pow_left₀ (by positivity) he 4).trans_eq (by ring)

/-- On a set where the residue map is injective this is extension by zero. -/
def liftInput (q : ℕ) (I : Finset Point) (g : Point → ℂ) (z : Vec q) : ℂ :=
  if z ∈ I.image (residue q) then g (Function.invFunOn (residue q) I z) else 0

theorem liftInput_residue {q : ℕ} {I : Finset Point} (hinj : Set.InjOn (residue q) ↑I)
    (g : Point → ℂ) {y : Point} (hy : y ∈ I) :
    liftInput q I g (residue q y) = g y := by
  rw [liftInput, ite_eq_left (mem_image_of_mem _ hy), hinj.leftInvOn_invFunOn hy]

theorem liftInput_sum {q : ℕ} [NeZero q] {I : Finset Point}
    (hinj : Set.InjOn (residue q) ↑I) (g : Point → ℂ) (h : Vec q → ℂ → ℂ)
    (hz : ∀ z, h z 0 = 0) :
    ∑ z, h z (liftInput q I g z) = ∑ y ∈ I, h (residue q y) (g y) := by
  have he : ∀ z ∈ (univ : Finset (Vec q)), z ∉ I.image (residue q) →
      h z (liftInput q I g z) = 0 := by
    intro z _ hn
    rw [liftInput, ite_eq_right hn, hz]
  rw [← sum_subset (subset_univ _) he, sum_image hinj]
  exact sum_congr rfl fun _ hy => by rw [liftInput_residue hinj g hy]

theorem liftInput_energy {q : ℕ} [NeZero q] {I : Finset Point}
    (hinj : Set.InjOn (residue q) ↑I) (g : Point → ℂ) (P : Vec q → Prop)
    [DecidablePred P] :
    ∑ z with P z, ‖liftInput q I g z‖ ^ 2 =
      ∑ y ∈ I with P (residue q y), ‖g y‖ ^ 2 := by
  rw [sum_filter, sum_filter]
  have he : ∀ z ∈ (univ : Finset (Vec q)), z ∉ I.image (residue q) →
      (if P z then ‖liftInput q I g z‖ ^ 2 else (0 : ℝ)) = 0 := by
    intro z _ hn
    simp [liftInput, hn]
  rw [← sum_subset (subset_univ _) he, sum_image hinj]
  exact sum_congr rfl fun _ hy => by rw [liftInput_residue hinj g hy]

theorem liftInput_norm {q : ℕ} [NeZero q] {I : Finset Point}
    (hinj : Set.InjOn (residue q) ↑I) (g : Point → ℂ) :
    ∑ z, ‖liftInput q I g z‖ ^ 2 = ∑ y ∈ I, ‖g y‖ ^ 2 := by
  simpa using liftInput_energy hinj g (fun _ => True)

theorem V_lift {q : ℕ} [NeZero q] {I : Finset Point}
    (hinj : Set.InjOn (residue q) ↑I) (g : Point → ℂ) (n : Point → ℕ) (x : Point) :
    (q : ℂ) ^ 3 * V (liftInput q I g) (residue q x) (n x) =
      ∑ y ∈ I, charKernel q n x y * g y := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [V, mul_inv_cancel_left₀ (pow_ne_zero 3 hq)]
  rw [liftInput_sum hinj g
    (fun z v => Finite.ram (Finite.quad (residue q x - z) - (n x : ZMod q)) * v) (fun _ => mul_zero _)]
  refine sum_congr rfl fun y _ => ?_
  rw [charKernel, ram_eq, Int.cast_sub, Int.cast_natCast, residue_quad, residue_sub]

end Odd4.Large
