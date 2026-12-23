module

public import Odd4.Finite.Plane
public import Odd4.Finite.CRT

/-!
# Selecting outputs in the two Chinese remainder coordinates

For the hyperplane estimate one fixes both output coordinates modulo L first.
For a polynomial selector one instead uses the radius constraint modulo d
first and retains all radii modulo L.
-/

@[expose] public section

noncomputable section

namespace Odd4.Finite

open Finset ZMod

section Slicing

variable {d L : ℕ} [NeZero d] [NeZero L]

/-- The projected centres at a prescribed output modulo L. -/
def slice (h : d.Coprime L) (E : Finset (Vec (d * L))) (r : Vec (d * L) → ZMod (d * L))
    (a : Vec L) (t : ZMod L) : Finset (Vec d) :=
  univ.filter fun u ↦ (crtVec h).symm (u, a) ∈ E ∧
    (ZMod.cast (r ((crtVec h).symm (u, a))) : ZMod L) = t

theorem sum_slice (h : d.Coprime L) (E : Finset (Vec (d * L))) (r : Vec (d * L) → ZMod (d * L))
    (H : Vec (d * L) → ℝ) :
    (∑ x ∈ E, H x) = ∑ a, ∑ t, ∑ u ∈ slice h E r a t, H ((crtVec h).symm (u, a)) := by
  have he : (∑ x ∈ E, H x) = ∑ x, if x ∈ E then H x else 0 := by
    rw [← sum_filter]
    simp
  rw [he, ← Equiv.sum_comp (crtVec h).symm, Fintype.sum_prod_type, sum_comm]
  refine Fintype.sum_congr _ _ fun a ↦ ?_
  unfold slice
  simp only [sum_filter]
  rw [sum_comm]
  refine Fintype.sum_congr _ _ fun u ↦ ?_
  by_cases hu : (crtVec h).symm (u, a) ∈ E <;> simp [hu]

/-- The complete transform modulo L, retaining the remaining input coordinate u. -/
def partialV (h : d.Coprime L) (F : Vec (d * L) → ℂ) (a : Vec L) (t : ZMod L) (u : Vec d) : ℂ :=
  V (splitInput h F u) a t

theorem partialV_energy (h : d.Coprime L) (F : Vec (d * L) → ℂ) :
    (∑ a, ∑ t, ∑ u, ‖partialV h F a t u‖ ^ 2) ≤ 16 * ∑ x, ‖F x‖ ^ 2 := by
  rw [← splitInput_energy h F, mul_sum]
  have hh := sum_le_sum (s := univ) (fun u _ ↦ V_energy (splitInput h F u))
  rw [sum_comm] at hh
  refine le_trans ?_ hh
  exact sum_le_sum fun a _ ↦ le_of_eq sum_comm

end Slicing

section Hyperplane

variable {p L : ℕ} [Fact p.Prime] [NeZero L]

/-- Formula (7.6), squared. The normal and intercept may vary with (a,t). -/
theorem V_plane_crt (hp : 2 < p) (h : p.Coprime L) (E : Finset (Vec (p * L)))
    (r : Vec (p * L) → ZMod (p * L))
    (hE : ∀ (a : Vec L) (t : ZMod L), ∃ (w : Vec p) (b : ZMod p), quad w ≠ 0 ∧
      ∀ x ∈ E, red L x = a → (ZMod.cast (r x) : ZMod L) = t → dotProduct w (red p x) = b)
    (F : Vec (p * L) → ℂ) :
    (∑ x ∈ E, ‖V F x (r x)‖ ^ 2) ≤ 32 / (p : ℝ) * ∑ y, ‖F y‖ ^ 2 := by
  rw [sum_slice h E r]
  calc
    _ ≤ ∑ a, ∑ t, (2 / (p : ℝ)) * ∑ u, ‖partialV h F a t u‖ ^ 2 := by
        refine sum_le_sum fun a _ ↦ sum_le_sum fun t _ ↦ ?_
        obtain ⟨w, b, hw, hwb⟩ := hE a t
        let r' : Vec p → ZMod p := fun u ↦ ZMod.cast (r ((crtVec h).symm (u, a)))
        have he : ∀ u ∈ slice h E r a t, dotProduct w u = b := by
          intro u hu
          obtain ⟨huE, hut⟩ := (mem_filter.mp hu).2
          simpa only [red_crtVec_left] using hwb _ huE (red_crtVec_right h u a) hut
        refine le_trans (le_of_eq ?_) (V_plane hp w hw b _ he r' (partialV h F a t))
        refine sum_congr rfl fun u hu ↦ ?_
        have hut := (mem_filter.mp hu).2.2
        rw [V_crt h, red_crtVec_left, red_crtVec_right, hut]
        rfl
    _ ≤ _ := by
        simp only [← mul_sum]
        refine (mul_le_mul_of_nonneg_left (partialV_energy h F)
          (show 0 ≤ 2 / (p : ℝ) by positivity)).trans_eq ?_
        ring

end Hyperplane

section Selector

variable {d L : ℕ} [NeZero d] [NeZero L]

/-- First apply the operator on the graph modulo d, preserving the L input. -/
def graphV (h : d.Coprime L) (P : Vec d → ZMod d) (F : Vec (d * L) → ℂ)
    (u : Vec d) (v : Vec L) : ℂ :=
  V (fun z ↦ splitInput h F z v) u (P u)

/-- Restricting to one radius modulo d costs at most sixteen in squared norm
from the complete transform in the remaining L coordinate. -/
theorem V_graph_crt (h : d.Coprime L) (E : Finset (Vec (d * L)))
    (r : Vec (d * L) → ZMod (d * L)) (P : Vec d → ZMod d)
    (hr : ∀ x ∈ E, (ZMod.cast (r x) : ZMod d) = P (red d x)) (F : Vec (d * L) → ℂ) :
    (∑ x ∈ E, ‖V F x (r x)‖ ^ 2) ≤ 16 * ∑ u, ∑ v, ‖graphV h P F u v‖ ^ 2 := by
  let H (x : Vec (d * L)) :=
    ‖V (graphV h P F (red d x)) (red L x) (ZMod.cast (r x))‖ ^ 2
  calc
    _ = ∑ x ∈ E, H x := by
        refine sum_congr rfl fun x hx ↦ ?_
        rw [V_crt_rev h, hr x hx]
        rfl
    _ ≤ ∑ x, H x := sum_le_univ_sum_of_nonneg (fun _ ↦ sq_nonneg _)
    _ ≤ _ := by
        rw [← Equiv.sum_comp (crtVec h).symm, Fintype.sum_prod_type, mul_sum]
        simp only [H, red_crtVec_left, red_crtVec_right]
        exact sum_le_sum fun u _ ↦ V_select univ
          (fun v ↦ ZMod.cast (r ((crtVec h).symm (u, v)))) (graphV h P F u)

end Selector

end Odd4.Finite
