module

public import Odd4.Recovery.Interpolation
public import Odd4.Recovery.Separate

/-!
# Recovering the next coordinate of the polynomial

A coefficient function is separately quadratic along the unprocessed
coordinates and independent of the processed ones. The interpolation
nodes in a new coordinate are fixed across a large family of lines.
We evaluate a coefficient function at those nodes and form the three
integer linear combinations from the interpolation formula. All three
new functions are independent of the new coordinate. The coefficient
bounds force the terms above the permitted degree to vanish.
-/

@[expose] public section

namespace Odd4.Recovery

open Finset Function

variable {S T : Finset Point} {J : Finset (Fin 4)} {i : Fin 4}
variable {f g : Point → ℤ} {B R C k : ℕ} {p : Nodes}

lemma QuadraticOn.const (s : Finset ℤ) (a : ℤ) : QuadraticOn s (fun _ => a) :=
  ⟨1,0,0,a,one_ne_zero,by simp⟩

lemma QuadraticOn.scale {s : Finset ℤ} {u : ℤ → ℤ} (h : QuadraticOn s u) (z : ℤ) :
    QuadraticOn s (fun x => z * u x) := by
  obtain ⟨d,a,b,c,hd,hu⟩ := h
  refine ⟨d,z*a,z*b,z*c,hd,?_⟩
  intro x hx
  linear_combination z * hu x hx

lemma QuadraticOn.add {s : Finset ℤ} {u v : ℤ → ℤ}
    (hu : QuadraticOn s u) (hv : QuadraticOn s v) :
    QuadraticOn s (fun x => u x + v x) := by
  obtain ⟨d,a,b,c,hd,hu⟩ := hu
  obtain ⟨e,l,m,n,he,hv⟩ := hv
  refine ⟨d*e,e*a+d*l,e*b+d*m,e*c+d*n,mul_ne_zero hd he,?_⟩
  intro x hx
  linear_combination e * hu x hx + d * hv x hx

/-- The dependence on coordinates in `J` has been extracted explicitly.
The remaining function is separately quadratic on `S`. -/
structure Regular (S : Finset Point) (J : Finset (Fin 4)) (f : Point → ℤ) : Prop where
  sep : Separate S f
  fixed : ∀ i ∈ J, ∀ (x : Point) (t : ℤ), f (update x i t) = f x

lemma Regular.const (S : Finset Point) (J : Finset (Fin 4)) (z : ℤ) :
    Regular S J (fun _ => z) :=
  ⟨fun _ _ => QuadraticOn.const _ _,fun _ _ _ _ => rfl⟩

lemma Regular.scale (h : Regular S J f) (z : ℤ) : Regular S J (fun x => z * f x) :=
  ⟨fun i x => (h.sep i x).scale z,fun i hi x t => by rw [h.fixed i hi x t]⟩

lemma Regular.add (h : Regular S J f) (h' : Regular S J g) :
    Regular S J (fun x => f x + g x) :=
  ⟨fun i x => (h.sep i x).add (h'.sep i x),
    fun i hi x t => by rw [h.fixed i hi x t,h'.fixed i hi x t]⟩

/-- A common node `a` can be substituted into the new coordinate `i`
without disturbing the restrictions on the other axes. -/
lemma Regular.at_node (h : Regular S J f) {a : ℤ} (ha : ∀ x ∈ T, update x i a ∈ S) :
    Regular T (insert i J) (fun x => f (update x i a)) := by
  constructor
  · intro j x
    by_cases hji : j = i
    · subst j
      simp only [update_idem]
      exact QuadraticOn.const _ _
    · have hsub : axis T j x ⊆ axis S j (update x i a) := by
        intro t ht
        have ht' := ha _ (mem_axis.mp ht)
        rw [update_comm hji] at ht'
        exact mem_axis.mpr ht'
      simp only [update_comm hji]
      exact (h.sep j _).mono hsub
  · intro j hj x t
    by_cases hji : j = i
    · subst j
      rw [update_idem]
    · rw [update_comm hji, h.fixed _ ((mem_insert.mp hj).resolve_left hji)]

/-- Quantitative bound on a coefficient of residual degree `k`. -/
structure Coeff (B R k : ℕ) (S : Finset Point) (J : Finset (Fin 4))
    (f : Point → ℤ) : Prop where
  reg : Regular S J f
  bound : ∀ x ∈ S, Size B R 1 k (f x)

lemma Coeff.zero (B R k : ℕ) (S : Finset Point) (J : Finset (Fin 4)) :
    Coeff B R k S J (fun _ => 0) :=
  ⟨Regular.const _ _ _,fun _ _ => Size.of_zero _ _ _ _⟩

lemma Coeff.enlarge (h : Coeff B R k S J f) (hB : B ≤ C) : Coeff C R k S J f :=
  ⟨h.reg,fun x hx => (h.bound x hx).change_base hB⟩

lemma Coeff.add (h : Coeff B R k S J f) (h' : Coeff C R k S J g) :
    Coeff (B+C) R k S J (fun x => f x + g x) := by
  refine ⟨h.reg.add h'.reg,?_⟩
  intro x hx
  have hb := add_le_add (h.bound _ hx) (h'.bound _ hx)
  exact (abs_add_le _ _).trans (by simpa only [pow_one,← add_mul,Nat.cast_add] using hb)

lemma Coeff.when (h : Coeff B R k S J f) (P : Prop) [Decidable P] :
    Coeff B R k S J (fun x => if P then f x else 0) := by
  by_cases hp : P
  · simpa only [ite_eq_left hp] using h
  · simp only [ite_eq_right hp]
    exact Coeff.zero _ _ _ _ _

/-- A common small triple in coordinate `i`. The original line is long
enough for a second, widely separated triple of nodes on that line. -/
structure Sample (B R : ℕ) (S T : Finset Point) (i : Fin 4) (p : Nodes) : Prop where
  base : 8 ≤ B
  scale : B^30 ≤ R
  window : S ⊆ cube (B*R)
  subset : T ⊆ S
  short : p.Short (B^4)
  nodes : ∀ x ∈ T, p.In (axis S i x)
  long : ∀ x ∈ T, R ≤ B * (axis S i x).card

namespace Sample

/-- Interpolate a single coefficient function, without assuming a
particular value of its residual degree. -/
private theorem coefficients (h : Sample B R S T i p) (hf : Coeff B R k S J f) :
    ∃ f₀ f₁ f₂ : Point → ℤ,
      Regular T (insert i J) f₀ ∧ Regular T (insert i J) f₁ ∧ Regular T (insert i J) f₂ ∧
      (∀ x ∈ T, p.den * f x = f₂ x * (x i)^2 + f₁ x * x i + f₀ x) ∧
      ∀ x ∈ T, Size B R 29 k (f₀ x) ∧ Size B R 29 k (f₁ x * (R : ℤ)) ∧
        Size B R 29 k (f₂ x * (R : ℤ) * (R : ℤ)) := by
  let F (x : Point) (t : ℤ) := f (update x i t)
  have ha := hf.reg.at_node (i := i) (a := p.a) (T := T)
    (fun x hx => mem_axis.mp (h.nodes _ hx).1)
  have hb := hf.reg.at_node (i := i) (a := p.b) (T := T)
    (fun x hx => mem_axis.mp (h.nodes _ hx).2.1)
  have hc := hf.reg.at_node (i := i) (a := p.c) (T := T)
    (fun x hx => mem_axis.mp (h.nodes _ hx).2.2)
  refine ⟨fun x => p.coef₀ (F x), fun x => p.coef₁ (F x), fun x => p.coef₂ (F x),
    ?_,?_,?_,?_,?_⟩
  · exact ((ha.scale ((p.b-p.c)*p.b*p.c)).add (hb.scale ((p.c-p.a)*p.c*p.a))).add
      (hc.scale ((p.a-p.b)*p.a*p.b))
  · exact ((ha.scale (-((p.b-p.c)*(p.b+p.c)))).add
      (hb.scale (-((p.c-p.a)*(p.c+p.a))))).add (hc.scale (-((p.a-p.b)*(p.a+p.b))))
  · exact ((ha.scale (p.b-p.c)).add (hb.scale (p.c-p.a))).add (hc.scale (p.a-p.b))
  · intro x hx
    have ht : x i ∈ axis S i x := by rw [mem_axis,update_eq_self]; exact h.subset hx
    simpa only [F,update_eq_self] using Nodes.interpolate (h.nodes _ hx) (hf.reg.sep i x) ht
  · intro x hx
    have hB₁ : 1 ≤ B := le_trans (by decide) h.base
    exact Nodes.interpolation_bounds h.base (loss_le hB₁ (by decide) h.scale)
      (axis_in_window h.window i x) (h.long _ hx) (h.nodes _ hx) h.short (hf.reg.sep i x)
      (fun t ht => hf.bound _ (mem_axis.mp ht))

private lemma small (h : Sample B R S T i p) : B^29 < R :=
  loss_lt (le_trans (by decide) h.base) (by decide) h.scale

private lemma smallR (h : Sample B R S T i p) : 0 < R :=
  lt_of_le_of_lt (Nat.zero_le _) h.small

private lemma rescale29 {x : ℤ} (h : Size B R 29 k x) : Size (B^29) R 1 k x :=
  Size.rescale (m := 29) (k := 1) h

/-- A bounded coefficient is independent of the new coordinate on `T`. -/
theorem degree_zero (h : Sample B R S T i p) (hf : Coeff B R 0 S J f) :
    ∃ f₀ : Point → ℤ, Coeff (B^29) R 0 T (insert i J) f₀ ∧
      ∀ x ∈ T, p.den * f x = f₀ x := by
  obtain ⟨f₀,f₁,f₂,h₀,_,_,he,hb⟩ := h.coefficients hf
  refine ⟨f₀, ⟨h₀,fun _ hx => rescale29 (hb _ hx).1⟩, ?_⟩
  intro x hx
  obtain ⟨_,h₁,h₂⟩ := hb x hx
  have hz₁ := h₁.zero_of_small h.small
  have hz₂ := (h₂.of_mul (Int.natCast_ne_zero.mpr h.smallR.ne')).zero_of_small h.small
  simpa only [hz₁,hz₂,zero_mul,zero_add] using he x hx

/-- An order-`R` coefficient contributes a constant and a linear term. -/
theorem degree_one (h : Sample B R S T i p) (hf : Coeff B R 1 S J f) :
    ∃ f₀ f₁ : Point → ℤ, Coeff (B^29) R 1 T (insert i J) f₀ ∧
      Coeff (B^29) R 0 T (insert i J) f₁ ∧
      ∀ x ∈ T, p.den * f x = f₁ x * x i + f₀ x := by
  obtain ⟨f₀,f₁,f₂,h₀,h₁,_,he,hb⟩ := h.coefficients hf
  refine ⟨f₀,f₁,⟨h₀,fun _ hx => rescale29 (hb _ hx).1⟩,⟨h₁,?_⟩,?_⟩
  · intro x hx
    exact rescale29 (Size.cancel_R h.smallR (hb x hx).2.1)
  · intro x hx
    have hz₂ := (Size.cancel_R (k := 0) h.smallR (hb x hx).2.2).zero_of_small h.small
    simpa only [hz₂,zero_mul,zero_add] using he x hx

/-- An order-`R²` coefficient contributes at most a quadratic term. -/
theorem degree_two (h : Sample B R S T i p) (hf : Coeff B R 2 S J f) :
    ∃ f₀ f₁ f₂ : Point → ℤ, Coeff (B^29) R 2 T (insert i J) f₀ ∧
      Coeff (B^29) R 1 T (insert i J) f₁ ∧ Coeff (B^29) R 0 T (insert i J) f₂ ∧
      ∀ x ∈ T, p.den * f x = f₂ x * (x i)^2 + f₁ x * x i + f₀ x := by
  obtain ⟨f₀,f₁,f₂,h₀,h₁,h₂,he,hb⟩ := h.coefficients hf
  refine ⟨f₀,f₁,f₂,⟨h₀,fun _ hx => rescale29 (hb _ hx).1⟩,⟨h₁,?_⟩,⟨h₂,?_⟩,he⟩
  · intro x hx
    exact rescale29 (Size.cancel_R h.smallR (hb x hx).2.1)
  · intro x hx
    exact rescale29 (Size.cancel_R h.smallR (Size.cancel_R (k := 1) h.smallR (hb x hx).2.2))

/-- One common triple serves all the coefficient functions at once. -/
theorem exists_nodes (hB : 8 ≤ B) (hR : B^240 ≤ R) (hwin : S ⊆ cube (B*R))
    (hd : R^4 ≤ B * S.card) (i : Fin 4) :
    ∃ (T : Finset Point) (p : Nodes), S.card ≤ B^113 * T.card ∧ p.Distinct ∧
      Sample (B^8) R S T i p := by
  have hB₁ : 1 ≤ B := by omega
  have hB₈ : B ≤ B^8 := by simpa using pow_le_loss hB₁ (by decide : 1 ≤ 8)
  have hR₁ : 1 ≤ R := loss_le hB₁ (a := 0) (by decide) hR
  have h₄ : (B^8)^4 ≤ R := by rw [← pow_mul]; exact loss_le hB₁ (by decide) hR
  have h₃₀ : (B^8)^30 ≤ R := by rw [← pow_mul]; exact hR
  obtain ⟨U,hu,hu₀,hdeg⟩ := dense_axis hB hR₁ hwin hd i
  have hS := nonempty_of_card_bound (pow_pos hR₁ 4) hd
  have hU := nonempty_of_card_bound (card_pos.mpr hS) hu₀
  have hwin' := hwin.trans (cube_mono (Nat.mul_le_mul_right R hB₈))
  obtain ⟨p,T,hdis,hshort,ht,hcard,hn⟩ := common_nodes (hB.trans hB₈) h₄ hU
    (axis S i) (fun x _ => axis_in_window hwin' i x) hdeg
  refine ⟨T,p,?_,hdis,hB.trans hB₈,h₃₀,hwin',ht.trans hu,hshort,hn,
    fun x hx => hdeg x (ht hx)⟩
  exact hu₀.trans ((Nat.mul_le_mul (by omega : 2 ≤ B) hcard).trans (by ring_nf; exact le_rfl))

end Sample
end Odd4.Recovery
