module

public import Odd4.Large.Telescope
public import Odd4.Low.Chirp
public import Odd4.Recovery.Statement

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Large

/-!
# Adding the four quadratic phases to an arbitrary kernel

In place of an infinite Fourier series on each block, we sum the
differences of a chirp in each of the four output coordinates. On the
given box the sum of the norms of these differences is at most `time t`.
-/

open Odd4.Low Odd4.Recovery

theorem phase_of_square (R : ℕ) (t z : ℤ) :
    phase R t (z ^ 2) = quadOsc (slope R t) z := by
  rw [phase_osc, quadOsc, Low.slope]
  congr 1
  push_cast
  ring

theorem phase_Q (R : ℕ) (t : ℤ) (z : Point) :
    phase R t (Q z) = ∏ i, quadOsc (slope R t) (z i) := by
  unfold Q
  induction (Finset.univ : Finset (Fin 4)) using Finset.induction_on with
  | empty => simp [phase_osc]
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, phase_add, ih, phase_of_square]

theorem one_step {R : ℕ} (hR : 0 < R) (t : ℤ) {a : ℕ} (ha : a < R)
    {y : Point} (hy : y ∈ cube (4 * R)) (i : Fin 4) :
    ‖quadOsc (slope R t) ((↑(a + 1) : ℤ) - y i) -
        quadOsc (slope R t) ((a : ℤ) - y i)‖ ≤ time t / R := by
  have h := mem_cube.mp hy i
  have hz : |(a : ℤ) - y i| ≤ 6 * (R : ℤ) := by
    push_cast at h
    rw [abs_le]
    omega
  rw [show ((↑(a+1) : ℤ) - y i) = ((a : ℤ) - y i) + 1 by omega]
  change ‖step (quadOsc _) _‖ ≤ _
  rw [step_quadOsc, norm_mul, norm_quadOsc, one_mul]
  simpa only [diff_zero, pow_zero, mul_one] using diff_ratio_bound hR t 0 _ hz

variable {E S : Finset Point} {F : Point → ℂ} {M : Point → Point → ℂ} {K : ℝ}

theorem Controls.modulate (h : Controls E S M F K) {R : ℕ} (hR : 0 < R)
    (hE : ∀ x ∈ E, InBox R x) (hS : S ⊆ cube (4 * R)) (t : ℤ) (I : Finset (Fin 4)) :
    Controls E S (fun x y => M x y * ∏ i ∈ I, quadOsc (slope R t) ((x - y) i)) F
      ((4 * time t ^ 2) ^ I.card * K) := by
  induction I using Finset.induction_on with
  | empty => simpa using h
  | @insert i I hi ih =>
    let r (x : Point) := (x i).toNat
    let v (a : ℕ) (y : Point) := quadOsc (slope R t) ((a : ℤ) - y i)
    have hr (x : Point) (hx : x ∈ E) : r x ≤ R := by
      have := hE x hx i
      unfold r
      omega
    have hh := ih.rows hR r hr v (fun y _ => (norm_quadOsc _ _).le) (one_le_time t)
      (fun _ ha _ hy => one_step hR t ha (hS hy) i)
    intro g hg
    rw [card_insert_of_notMem hi, pow_succ', mul_assoc]
    refine le_trans (le_of_eq ?_) (hh g hg)
    apply sum_congr rfl
    intro x hx
    have he : ((r x) : ℤ) = x i := Int.toNat_of_nonneg (hE x hx i).1
    simp only [prod_insert hi, v, he, Pi.sub_apply]
    congr 2
    apply sum_congr rfl
    intros
    ring

theorem Controls.phase (h : Controls E S M F K) {R : ℕ} (hR : 0 < R)
    (hE : ∀ x ∈ E, InBox R x) (hS : S ⊆ cube (4 * R)) (t : ℤ) (n : Point → ℕ) :
    Controls E S (fun x y => M x y * Low.phase R t (Q (x - y) - n x)) F
      ((16 * time t ^ 4) ^ 2 * K) := by
  intro g hg
  have hh := h.modulate hR hE hS t univ g hg
  rw [card_univ, Fintype.card_fin] at hh
  rw [show (16 * time t ^ 4) ^ 2 = (4 * time t ^ 2) ^ 4 by ring]
  refine le_trans (le_of_eq ?_) hh
  apply sum_congr rfl
  intro x _
  have he : (∑ y ∈ S, M x y * Low.phase R t (Q (x - y) - n x) * g y) =
      Low.phase R t (-(n x : ℤ)) *
        ∑ y ∈ S, M x y * (∏ i, quadOsc (slope R t) ((x - y) i)) * g y := by
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [sub_eq_add_neg (Q (x - y)), phase_add, phase_Q]
    ring
  rw [he, norm_mul, norm_phase, one_mul]

end Odd4.Large
