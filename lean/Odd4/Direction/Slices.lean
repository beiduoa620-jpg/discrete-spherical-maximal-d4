module

public import Odd4.Direction.Exceptions
public import Odd4.Large.Transfer
public import Odd4.Finite.Slices

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Direction

/-!
# Incidence planes on the remaining residue classes

Each row has a rank. A point needs to constrain only rows whose rank
is at least its own. In a fixed congruence class modulo L we use a row
of minimal rank, so one short normal works for the entire class.
-/

open Odd4.Recovery Odd4.Sieve Odd4.Low Odd4.Large Odd4.Finite

def future (E : Finset Point) (r : Point → ℕ) (x : Point) :=
  E.filter (fun y => r x ≤ r y)

def Removable (R : ℕ) (E : Finset Point) (n : Point → ℕ) : Prop :=
  ∃ r : Point → ℕ, ∀ x ∈ E, ¬FullAt R (H R) (future E r x) n x

variable {R q p L : ℕ} {E X : Finset Point} {n r : Point → ℕ} {x y w : Point}

theorem residue_dot (p : ℕ) (w x : Point) :
    ((dotProduct w x : ℤ) : ZMod p) = dotProduct (residue p w) (residue p x) := by
  simp only [dotProduct, residue, Int.cast_sum, Int.cast_mul]

lemma short_step (hx : InBox R x) (hy : InBox R y) (he : y ≠ x)
    (hs : Split R q p L) (hc : residue L y = residue L x) :
    L ≤ R ∧ ∃ u ∈ cube (H R), y = x + L • u := by
  have hd (i : Fin 4) : (L : ℤ) ∣ y i - x i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact congrFun hc i
  have hxy (i : Fin 4) : |y i - x i| ≤ (R : ℤ) := by
    have a := hx i
    have b := hy i
    rw [abs_le]
    omega
  have hl : (0 : ℤ) < L := by exact_mod_cast hs.pos
  constructor
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    have hn : 0 < |y i - x i| := abs_pos.mpr (sub_ne_zero.mpr hi)
    have hdiv : (L : ℤ) ∣ |y i - x i| := by
      rw [← Int.natCast_natAbs, Int.dvd_natAbs]
      exact hd i
    exact_mod_cast (Int.le_of_dvd hn hdiv).trans (hxy i)
  · let u : Point := fun i => (y i - x i) / L
    have hu (i : Fin 4) : u i * (L : ℤ) = y i - x i := Int.ediv_mul_cancel (hd i)
    refine ⟨u,mem_cube.mpr ?_,?_⟩
    · intro i
      apply abs_le.mp
      apply (mul_le_mul_iff_left₀ hl).mp
      rw [← abs_of_pos hl, ← abs_mul, abs_of_pos hl, hu]
      exact (hxy i).trans (by exact_mod_cast hs.scale.le)
    · funext i
      rw [Pi.add_apply,Pi.smul_apply,nsmul_eq_mul,mul_comm (L : ℤ),hu]
      omega

lemma equal_dot (hx : InBox R x) (hy : InBox R y) (hy' : y ∈ E)
    (hs : Split R q p L) (hc : residue L y = residue L x)
    (ht : (n y : ZMod L) = n x) (hnot : q ∉ exceptional R E n x w) :
    dotProduct w y = dotProduct w x := by
  by_cases he : y = x
  · rw [he]
  obtain ⟨hl,u,hu,hxy⟩ := short_step hx hy he hs hc
  have hd : (L : ℤ) ∣ (n y : ℤ) - n x := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    exact sub_eq_zero.mpr ht
  have hm : L ∈ steps R (H R) E n x u := by
    rw [mem_steps, ← hxy]
    exact ⟨hl,hs.scale,hy',hd⟩
  rw [hxy, dotProduct_add, dotProduct_smul, exceptional_step hs hnot hu hm,
    smul_zero, add_zero]

theorem normal_field (h : Regular R) (hrem : Removable R E n) :
    ∃ (r : Point → ℕ) (w : Point → Point),
      ∀ x ∈ E, Normal R (H R) (future E r x) n x (w x) := by
  classical
  obtain ⟨r,hr⟩ := hrem
  choose! w hw using fun x hx => normal_exists h.H_ge (hr x hx)
  exact ⟨r,w,hw⟩

def mask (R : ℕ) (E : Finset Point) (n r : Point → ℕ) (w : Point → Point)
    (x : Point) := exceptional R (future E r x) n x (w x)


theorem plane (hX : X ⊆ E) (hE : ∀ x ∈ E, InBox R x)
    {W : Point → Point} (hw : ∀ x ∈ E, Normal R (H R) (future E r x) n x (W x))
    (hs : Split R q p L) (hnot : ∀ x ∈ X, q ∉ mask R E n r W x)
    (a : Vec L) (t : ZMod L) :
    ∃ (v : Vec p) (b : ZMod p), Finite.quad v ≠ 0 ∧
      ∀ y ∈ X, residue L y = a → (n y : ZMod L) = t → dotProduct v (residue p y) = b := by
  let : Fact p.Prime := ⟨hs.prime⟩
  let S := X.filter fun x => residue L x = a ∧ (n x : ZMod L) = t
  by_cases hn : S.Nonempty
  · obtain ⟨x,hx,hmin⟩ := exists_min_image S r hn
    obtain ⟨hx',hxa,hxt⟩ := mem_filter.mp hx
    have hw' := hw x (hX hx')
    have hq := hnot x hx'
    refine ⟨residue p (W x),dotProduct (residue p (W x)) (residue p x),?_,?_⟩
    · rw [← residue_quad, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
      exact hw'.good_prime hs (fun he => hq (mem_union_left _ he))
    · intro y hy hya hyt
      have hyr := hmin y (mem_filter.mpr ⟨hy,hya,hyt⟩)
      have hy' : y ∈ future E r x := mem_filter.mpr ⟨hX hy,hyr⟩
      rw [← residue_dot, ← residue_dot, equal_dot (hE x (hX hx')) (hE y (hX hy)) hy'
        hs (hya.trans hxa.symm) (hyt.trans hxt.symm) hq]
  · refine ⟨fun i => if i = 0 then 1 else 0, 0, ?_,?_⟩
    · simp [Finite.quad]
    · intro y hy hya hyt
      exact (hn ⟨y,mem_filter.mpr ⟨hy,hya,hyt⟩⟩).elim

theorem plane_image {W : Point → Point} (hX : X ⊆ E)
    (hinj : Set.InjOn (residue (p*L)) ↑X) (hE : ∀ x ∈ E, InBox R x)
    (hw : ∀ x ∈ E, Normal R (H R) (future E r x) n x (W x))
    (hs : Split R (p*L) p L) (hnot : ∀ x ∈ X, p*L ∉ mask R E n r W x)
    (a : Vec L) (t : ZMod L) :
    ∃ (v : Vec p) (b : ZMod p), Finite.quad v ≠ 0 ∧
      ∀ z ∈ X.image (residue (p*L)), red L z = a →
        (ZMod.cast (radiusMap (p*L) X n z) : ZMod L) = t → dotProduct v (red p z) = b := by
  obtain ⟨v,b,hv,hb⟩ := plane hX hE hw hs hnot a t
  refine ⟨v,b,hv,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  rw [red_residue (Nat.dvd_mul_left L p), red_residue (Nat.dvd_mul_right p L),
    radiusMap_apply hinj n hx, ZMod.cast_natCast (Nat.dvd_mul_left L p)]
  exact hb x hx


def retained (R : ℕ) (E : Finset Point) (n r : Point → ℕ) (W : Point → Point)
    (q : ℕ) := E.filter (fun x => q ∉ mask R E n r W x)

theorem retained_block [NeZero q] (h : Regular R)
    {W : Point → Point} (hE : ∀ x ∈ E, InBox R x)
    (hw : ∀ x ∈ E, Normal R (H R) (future E r x) n x (W x))
    (hs : Split R q p L) (f : Point → ℂ)
    {M : ℝ} (hf : (∑ y ∈ pad R, ‖f y‖ ^ 2) ≤ M ^ 2) :
    BlockBound R q (retained R E n r W q) n f
      (32 / (J R : ℝ) ^ 128 * M ^ 2) := by
  obtain rfl := hs.eq
  have : Fact p.Prime := ⟨hs.prime⟩
  have : NeZero L := ⟨hs.pos.ne'⟩
  intro X hX hinj I hI hi g hg
  have hx : X ⊆ E := fun x h => (mem_filter.mp (hX h)).1
  have hn : ∀ x ∈ X, p * L ∉ mask R E n r W x := fun x h => (mem_filter.mp (hX h)).2
  rw [energy_image hinj]
  refine (V_plane_crt (hs.odd h) hs.cop _ _ (plane_image hx hinj hE hw hs hn) _).trans ?_
  rw [liftInput_norm hi]
  apply mul_le_mul _ _ (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
  · have hj := J_pos R
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hs.large.le)
  · exact (sum_le_sum (fun y hy => pow_le_pow_left₀ (norm_nonneg _) (hg y hy) 2)).trans
      ((sum_le_sum_of_subset_of_nonneg hI (fun _ _ _ => sq_nonneg _)).trans hf)


end Odd4.Direction
