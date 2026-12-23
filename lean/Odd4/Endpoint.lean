module

public import Odd4.Atom
public import Odd4.Jacobi

@[expose] public section

noncomputable section
open Finset

namespace Odd4

/-!
# From the trimmed estimate to the endpoint

Jacobi's formula provides the numerical bound needed by the preceding
geometric argument. The implication below is proved for complex functions.
The remaining analytic input is exactly the finite estimate (2.1).
-/

theorem sphere_lower : SphereLower := by
  intro n hn
  rw [jacobi hn]
  apply Nat.mul_le_mul_left
  have mem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, hn.pos.ne'⟩
  exact single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) mem

theorem sphere_lower_real {n : ℕ} (hn : Admissible n) :
    8 * (n : ℝ) ≤ (sphere n).card := by
  exact_mod_cast sphere_lower n hn

theorem weak22_odd_of_linearized {C : ℝ} (h : LinearizedTrim C) :
    Weak22 (fun n : ℕ => Odd n) (4 * C + 81 / 16) :=
  weak22_of_linearized h sphere_lower ⟨1, odd_one⟩ (fun _ => admissible_of_odd)

theorem weak22_admissible_of_linearized {C : ℝ} (h : LinearizedTrim C) :
    Weak22 Admissible (4 * C + 81 / 16) :=
  weak22_of_linearized h sphere_lower ⟨1, admissible_one⟩ (fun _ hn => hn)

/-- The original question, with strict level sets and a universal constant. -/
def OddEndpoint : Prop :=
  ∃ K : ℝ, 0 < K ∧ Weak22 (fun n : ℕ => Odd n) K

theorem oddEndpoint_of_trimmed {C : ℝ} (hC : 0 ≤ C) (h : TrimmedStrong C) :
    OddEndpoint :=
  ⟨4 * C + 81 / 16, by positivity,
    weak22_odd_of_linearized ((linearizedTrim_iff_trimmedStrong C).mpr h)⟩

theorem oddEndpoint_of_finite {C : ℝ} (hC : 0 ≤ C) (h : LinearizedTrim C) :
    OddEndpoint :=
  ⟨4 * C + 81 / 16, by positivity, weak22_odd_of_linearized h⟩

end Odd4

