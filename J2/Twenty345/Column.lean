module

public import J2.Twenty345.Input
public import J2.TwoFiftyFive.Triple.Column
public import J2.TwoFiftyFive.Triple.Factors

/-! # Sixteen clock nodes and a quadratic numerator for the triple-root residues -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial Poles ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {K : Type*} [Field K] {s : Finset K} {m : K → ℕ}
    {P Q R : Plane K} {f : K[X]} {u c J : K} {A : K[X]}

/-- The extra nodes are assigned multiplicity zero. The coefficients of the
interpolant are kept in the original field, including the six-triple case. -/
structure Column (f : K[X]) (s : Finset K) (m : K → ℕ) (u c : K) (A : K[X]) : Prop where
  count : s.card = 16
  total : (∑ i ∈ s, m i) = 20
  upper : ∀ i ∈ s, m i ≤ 3
  simple : 0 < num s m 1
  triple : 4 ≤ num s m 3
  doubles : fibre s m 2 = group f 2
  roots : fibre s m 3 = group f 3
  factor : f = ∏ i ∈ s, (X-C i)^m i
  source : u ≠ 0
  signed : Signed s id (sign m) u (C 1)
  constant : c ≠ 0
  degree : A.natDegree+4 ≤ num s m 3
  powers : ∀ i ∈ s, m i = 3 → A.eval i ^ 7 * phase s id m i = c

theorem column_of_moments [CharZero K] [IsAlgClosed K] {n : ℕ} (h : Face 2 3 5 4 20 P Q f J)
    (h₀ : f.rootMultiplicity 0 = 1) (hu' : ∀ t, f.rootMultiplicity t ≤ 3)
    (hn' : 3 ≤ n) (hm' : PowerMoments f 3 7 n) (h₄ : 4 ≤ (group f 3).card) :
    ∃ s m u c A, Column f s m u c A ∧ A.natDegree+n < (group f 3).card := by
  obtain ⟨S,hS⟩ := h.clock
  have hh : 1 < S.natDegree := by
    have he : group f 3 ⊆ S.roots.toFinset := (Finset.filter_subset _ _).trans hS.support
    exact lt_of_lt_of_le (by decide : 1 < 4) (h₄.trans ((Finset.card_le_card he).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' _))))
  obtain ⟨s,u,hu,he,hs,ht,hf,hv⟩ := clock_input hS h.monic
    (by rw [h.degree]; decide) hh
  let m := fun i => f.rootMultiplicity i
  have hm (k : ℕ) (hk : 0 < k) : fibre s m k = group f k := by
    ext i
    rw [mem_fibre,mem_group hk]
    exact ⟨And.right,fun hi => ⟨hs ((GD.root_mem h.monic.ne_zero).mpr (by omega)),hi⟩⟩
  have h₃ := hm 3 (by decide)
  rw [h.degree] at he ht
  obtain ⟨c,w,hc,hw,hl,hn⟩ := hm'.witness (by decide)
  obtain ⟨A,hA,ha⟩ := hw.interpolate (Finset.card_pos.mp (by have := h₄; omega)) hn
  refine ⟨s,m,u,c,A,⟨by omega,ht,fun i _ => hu' i,?_,by rw [num,h₃]; exact h₄,
    hm 2 (by decide),h₃,hf,hu,by norm_num [sign,m] at hv ⊢; exact hv,hc,by rw [num,h₃]; omega,?_⟩,hA⟩
  · exact Finset.card_pos.mpr ⟨0,mem_fibre.mpr
      ⟨hs ((GD.root_mem h.monic.ne_zero).mpr (by rw [h₀]; decide)),h₀⟩⟩
  intro i hi hi'
  have hg : i ∈ group f 3 := h₃ ▸ (mem_fibre.mpr ⟨hi,hi'⟩ : i ∈ fibre s m 3)
  have e := hl i hg
  have ev := eval_amplitude hf hi
  change f.rootMultiplicity i = 3 at hi'
  rw [hi'] at ev
  rw [ev,product_phase,← mul_assoc,← mul_pow,show fibre s f.rootMultiplicity 3 = _ from h₃] at e
  have hr := sites_derivative id hg
  change (derivative (nodes (group f 3))).eval i = _ at hr
  rw [ha i hg,hr]
  exact e

theorem Input.column [CharZero K] [IsAlgClosed K] (h : Input P Q R f J) :
    ∃ s m u c A, Column f s m u c A := by
  obtain ⟨s,m,u,c,A,hA,_⟩ := column_of_moments h.toFace h.zero h.upper le_rfl h.law h.lower
  exact ⟨s,m,u,c,A,hA⟩

namespace Column

variable (h : Column f s m u c A)
include h

theorem bounds : num s m 3 ≤ 6 ∧ 2*num s m 2+3*num s m 3 ≤ 19 ∧
    num s m 0+4 = 2*num s m 3+num s m 2 ∧ A.natDegree ≤ 2 := by
  have := h.simple
  have := h.count
  have := h.total
  have := h.degree
  have := counts h.upper
  omega

theorem shapes :
    Shape s m 4 0 8 4 ∨ Shape s m 4 1 6 5 ∨ Shape s m 4 2 4 6 ∨ Shape s m 4 3 2 7 ∨
    Shape s m 5 0 5 6 ∨ Shape s m 5 1 3 7 ∨ Shape s m 5 2 1 8 ∨ Shape s m 6 0 2 8 := by
  have hs (n d l g : ℕ) : Shape s m n d l g ↔
      num s m 3 = n ∧ num s m 2 = d ∧ num s m 1 = l ∧ num s m 0 = g :=
    ⟨fun v => ⟨v.triples,v.doubles,v.singles,v.extra⟩,
      fun v => ⟨h.upper,v.1,v.2.1,v.2.2.1,v.2.2.2⟩⟩
  simp only [hs]
  have := h.triple
  have := h.bounds
  have := h.total
  have := (counts h.upper).2
  have ht : num s m 3 = 4 ∨ num s m 3 = 5 ∨ num s m 3 = 6 := by omega
  rcases ht with ht|ht|ht
  · have hd : num s m 2 = 0 ∨ num s m 2 = 1 ∨ num s m 2 = 2 ∨ num s m 2 = 3 := by omega
    rcases hd with hd|hd|hd|hd
    · exact .inl ⟨ht,hd,by omega,by omega⟩
    · exact .inr (.inl ⟨ht,hd,by omega,by omega⟩)
    · exact .inr (.inr (.inl ⟨ht,hd,by omega,by omega⟩))
    · exact .inr (.inr (.inr (.inl ⟨ht,hd,by omega,by omega⟩)))
  · right; right; right; right
    have hd : num s m 2 = 0 ∨ num s m 2 = 1 ∨ num s m 2 = 2 := by omega
    rcases hd with hd|hd|hd
    · exact .inl ⟨ht,hd,by omega,by omega⟩
    · exact .inr (.inl ⟨ht,hd,by omega,by omega⟩)
    · exact .inr (.inr (.inl ⟨ht,hd,by omega,by omega⟩))
  · right; right; right; right; right; right; right
    exact ⟨ht,by omega,by omega,by omega⟩

theorem equation : let q := part s id m
    bracket (q 3) (q 2) (q 1) (q 0) = C u := by
  have hn := h.signed.numerator_eq (Set.injOn_id _) (by rw [h.count]; decide)
  rw [(factored id h.upper).2] at hn
  exact hn

theorem quotient [CharZero K] : let q := part s id m
    q 3 ∣ A^7*q 2^4*q 1-C (49*c/u^2)*q 0^2 := by
  let q := part s id m
  dsimp only
  apply sites_dvd (fun i _ j _ hij => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hij))
  intro i hi
  have h₀ : (q 3).eval i = 0 := sites_eval id hi
  have hv := congrArg (eval i) h.equation
  change (bracket (q 3) (q 2) (q 1) (q 0)).eval i = _ at hv
  simp only [bracket,eval_add,eval_sub,eval_mul,eval_ofNat,eval_C,h₀,mul_zero,zero_mul,
    add_zero,sub_zero] at hv
  obtain ⟨hi,he⟩ := mem_fibre.mp hi
  have hp := h.powers i hi he
  rw [phase_triple h.upper id hi he] at hp
  change A.eval i^7 * ((derivative (q 3)).eval i^2 * (q 2).eval i^6 * (q 1).eval i^3) = c at hp
  change (A^7*q 2^4*q 1-C (49*c/u^2)*q 0^2).eval i = 0
  simp only [eval_sub,eval_mul,eval_C,eval_pow]
  rw [sub_eq_zero,
    div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ h.source),← hv,← hp]
  ring

end Column
end J2.Twenty345
