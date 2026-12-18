module

public import J2.Twenty345.Couple

/-! # Two affine factors control all three root polynomials -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Poles Minors Residue Hankel
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f A : K[X]} {T : ℕ → Plane K}
    {s : Finset K} {m : K → ℕ} {u c : K}
    {z v : K} {G W : Plane K} {i j : ℕ} {α a : K → K}
variable {U : K[X]}

structure Link (f : K[X]) (s : Finset K) (m : K → ℕ) (u c : K) (A U : K[X]) (v : K)
    : Prop extends Column f s m u c A where
  shape : Remaining s m
  linearA : A.natDegree = 1
  linearU : U.natDegree ≤ 1
  scale : v ≠ 0
  eqn : ∀ i ∈ fibre s m 3, A.eval i^5*U.eval i = v*(part s id m 0).eval i

theorem Input.link_spots (h : Input P Q R f J) (b : Spots P Q f J α a) (ht : Moments P Q T) :
    ∃ s m u A U v, Link f s m u (3*J^2/49) A U v ∧
      (principalDet (forward T 40) 6 = 0 ↔ U = 1) ∧
      ∀ z ∈ group f 3, A.eval z = first f a z*(derivative (nodes (group f 3))).eval z := by
  obtain ⟨s,m,u,A,g,hA⟩ := h.reselect b ht
  obtain ⟨U,hU,he,d,hd,hD⟩ := h.selector b ht
  have hs := h.remaining g
  refine ⟨s,m,u,A,U,-3*J*d/u,⟨g,hs,g.linear hs,hU,by norm_num [h.jn,hd,g.source],?_⟩,he,hA⟩
  intro i hi
  rw [g.roots] at hi
  have e := (b i hi).ratio
  rw [nodes_amplitude hi (g.split hs)] at e
  specialize hD i hi
  rw [curved] at hD
  rw [hA i hi,div_mul_eq_mul_div,eq_div_iff g.source,← g.product hs hi,← hD]
  linear_combination ((derivative (nodes (group f 3))).eval i)^3*U.eval i*
    (part s id m 0).eval i*e

theorem Input.link (h : Input P Q R f J) (ht : Moments P Q T) :
    ∃ s m u A U v, Link f s m u (3*J^2/49) A U v ∧ (principalDet (forward T 40) 6 = 0 ↔ U = 1) := by
  obtain ⟨_,_,b⟩ := h.spots
  obtain ⟨s,m,u,A,U,v,g,he,_⟩ := h.link_spots b ht
  exact ⟨s,m,u,A,U,v,g,he⟩

namespace Link
variable (h : Link f s m u c A U v)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem a_ne {i : K} (hi : i ∈ fibre s m 3) : A.eval i ≠ 0 := by
  obtain ⟨hi,hm⟩ := mem_fibre.mp hi
  intro he
  apply h.constant
  rw [← h.powers i hi hm,he,zero_pow (by decide),zero_mul]

omit [CharZero K] [IsAlgClosed K] in
theorem at_triple {i : K} (hi : i ∈ fibre s m 3) :
    U.eval i ≠ 0 ∧ (part s id m 0).eval i ≠ 0 := by
  have hn := h.product h.shape (h.roots ▸ hi)
  have hg := right_ne_zero_of_mul (hn.trans_ne h.source)
  exact ⟨right_ne_zero_of_mul ((h.eqn i hi).trans_ne (mul_ne_zero h.scale hg)),hg⟩

omit [IsAlgClosed K] in
theorem single {i : K} (hi : i ∈ fibre s m 3) :
    (part s id m 1).eval i = 49*c/(u^2*v^2)*A.eval i^3*U.eval i^2 := by
  have ha := h.a_ne hi
  have hq := h.quotient
  dsimp only at hq
  rw [Column.empty h.shape] at hq
  have he := (dvd_iff_isRoot.mpr (sites_eval id hi)).trans hq
  have ht := dvd_iff_isRoot.mp he
  simp only [IsRoot,eval_sub,eval_mul,eval_pow,one_pow,mul_one,eval_C,id_eq,
    sub_eq_zero] at ht
  have hh := h.eqn i hi
  field_simp [h.source,h.scale]
  apply mul_left_cancel₀ (pow_ne_zero 7 ha)
  rw [div_mul_eq_mul_div,eq_div_iff (pow_ne_zero 2 h.source)] at ht
  linear_combination v^2*ht - 49*c*(A.eval i^5*U.eval i+v*(part s id m 0).eval i)*hh

end Link

end J2.Twenty345
