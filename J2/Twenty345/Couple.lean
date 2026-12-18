module

public import J2.Twenty345.Selector

/-! # Coupling the two tangent coefficients to the signed node equation -/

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

omit [CharZero K] [IsAlgClosed K] in
theorem factors (h : ∀ i ∈ s, m i ≤ 3) :
    ∏ i ∈ s, (X-C i)^m i = (part s id m 3)^3*(part s id m 2)^2*part s id m 1 := by
  induction s using Finset.induction_on with
  | empty => simp [part,sites,fibre]
  | @insert i s hi ih =>
    have hh := h i (Finset.mem_insert_self ..)
    rw [Finset.prod_insert hi,ih (fun j hj => h j (Finset.mem_insert_of_mem hj)),
      part_insert hi,part_insert hi,part_insert hi,id_eq]
    interval_cases m i <;> norm_num <;> ring

namespace Column
variable (h : Column f s m u c A) (hs : Remaining s m)
include h hs

omit [CharZero K] [IsAlgClosed K] h in
theorem empty : part s id m 2 = 1 := by
  rw [part,Finset.card_eq_zero.mp hs.doubles]
  simp [sites]

omit [CharZero K] [IsAlgClosed K] hs in
theorem triples : part s id m 3 = nodes (group f 3) := by rw [part,h.roots];rfl

omit [CharZero K] [IsAlgClosed K] in
theorem split : f = nodes (group f 3)^3*part s id m 1 := by
  rw [← h.triples,h.factor,factors h.upper,empty hs,one_pow,mul_one]

omit [CharZero K] [IsAlgClosed K] in
theorem product (hz : z ∈ group f 3) :
    7*(derivative (nodes (group f 3))).eval z*(part s id m 1).eval z*
      (part s id m 0).eval z = u := by
  have hv := congrArg (eval z) h.equation
  have h₀ : (nodes (group f 3)).eval z = 0 := by rw [nodes_split hz];simp
  simp only [h.triples,empty hs,bracket,eval_add,eval_sub,eval_mul,eval_ofNat,eval_C,
    h₀,mul_zero,zero_mul,mul_one,add_zero,sub_zero] at hv
  exact hv

end Column

namespace Spot
variable (g : Spot P Q f J z u a)
include g
omit [IsAlgClosed K] in
theorem first_ne : first f a z ≠ 0 := by norm_num [first,g.ne,g.unit]

omit [IsAlgClosed K] in
theorem law : first f a z^7*amplitude f 3 z^3 = 3*J^2/49 := by
  have he : J = 189*a z^7*amplitude f 3 z^5/128 := by linear_combination g.source/128
  rw [first,he];ring

omit [IsAlgClosed K] in
theorem ratio : 7*first f a z^5*amplitude f 3 z = -3*J*second f a z := by
  rw [first,second]
  linear_combination -9*a z^3*amplitude f 3 z/1024*g.source

end Spot

namespace Input
variable (h : Input P Q R f J) (b : Spots P Q f J α a)
include h b

theorem reselect (ht : Moments P Q T) :
    ∃ s m u A, Column f s m u (3*J^2/49) A ∧
      ∀ z ∈ group f 3, A.eval z = first f a z*(derivative (nodes (group f 3))).eval z := by
  obtain ⟨s,m,u,c,B,hc⟩ := h.column
  have hs := h.profile.1
  obtain ⟨A,hA,ha⟩ := (h.initial b ht).interpolate (Finset.card_pos.mp (by omega))
    (fun i hi => (b i hi).first_ne)
  refine ⟨s,m,u,A,?_,ha⟩
  refine { hc with constant := by norm_num [h.jn], degree := ?_, powers := ?_ }
  · rw [num,hc.roots]; omega
  intro i hi hm
  have hg : i ∈ group f 3 := hc.roots ▸ (mem_fibre.mpr ⟨hi,hm⟩ : i ∈ fibre s m 3)
  have e := (b _ hg).law
  have ev := eval_amplitude hc.factor hi
  rw [hm] at ev
  rw [ev,product_phase,← mul_assoc,← mul_pow,hc.roots] at e
  have hr := sites_derivative id hg
  change (derivative (nodes (group f 3))).eval i = _ at hr
  rw [ha i hg,hr]
  exact e

end Input

end J2.Twenty345
