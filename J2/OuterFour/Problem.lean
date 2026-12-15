module

public import J2.OuterFour.Scaling
public import J2.OuterFour.ThirdScale

/-! # Reduction of both remaining fourfold branches to a common algebraic system -/

@[expose] public section
noncomputable section
namespace J2.OuterFour
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K]
    {P Q R T U V W : Plane K} {J a b z c d s l t w : K}
    {p q e g N A B F L D M f u v h : K[X]} {m n k i j : ℕ}

open Good Variation

open GD Opposite SevenPairs
variable {H E S : K[X]} {α : K}

/-- All field-valued conditions used for the two residual cases.
The source constant and all three corrections are shared by both tests. -/
structure Problem (j : ℕ) (H f u v h : K[X]) (t J : K) : Prop where
  mother : Mother H (3-j/2)
  face_eq : f = face H j
  source : J ≠ 0
  system : System f u v h t
  pole : f ∣ v*cover 1 j
  outer : Test f u v h 1 J 1
  inner : j = 4 → ∃ r : K, r ≠ 0 ∧ Test f u v h 0 J r
  simple : ∃ z, H.eval z = 0 ∧ Simple f h z J
  third : ∃ N, Three f u v h N ∧ N.natDegree ≤ 23

theorem Split.problem [CharZero K] [IsAlgClosed K] (e : Split g L j) (S : Stage P Q a g)
    (p : Input P Q R F J a b) :
    ∃ H f u v h : K[X], ∃ t J, Problem j H f u v h t J := by
  obtain ⟨w,hw,hz⟩ := e.root (n := 4) (.inr rfl)
  obtain ⟨H,r⟩ := e.factored S hw hz
  let t := b/2
  have ht : b = 2*t := by unfold t; ring
  obtain ⟨T,u,v,h,_,_,_,hr,hd⟩ := e.envelope S p (e.face a) (e.covers r) ht
  have S' := shifted S t
  obtain ⟨J',hn,hj,_⟩ := e.source S'
  obtain ⟨k,hk,ho⟩ := e.test S' (e.face a) hr.full hj hn hz
  obtain ⟨z,hH,hs⟩ := e.satellite S' (e.face a) hr.full hj r hw hz hd
  let s := (a^2*(w^2)^7)⁻¹
  let l := k⁻¹
  have hs' : s ≠ 0 := by simp [s,S.sep,hw]
  have hl := inv_ne_zero hk
  have he : j = 0 ∨ j = 4 := by have := e.shape; tauto
  obtain ⟨N,hN⟩ := hr.third hn hj
  obtain ⟨M,hM,dM⟩ := hN.bounded hr.deg
    (forcing_degree hr.du hr.dv (h_degree hr.system hr.deg.le))
  refine ⟨_,_,_,_,_,_,_,e.mother S r (pow_ne_zero _ hw),r.face_scale he hw S.sep,?_,
    hr.system.rescale s l w,scale_pole (descend_dvd hd) hw hs' _,?_,?_,
    ⟨z,hH,hs.rescale s l⟩,⟨_,hM.rescale s l w,(scale_degree ..).trans dM⟩⟩
  · exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hs' (pow_ne_zero _ hw)))
      (pow_ne_zero _ hl)) hn
  · rw [← mul_one w] at ho
    have hm := ho.rescale hs' hl hw
    rw [inv_mul_cancel₀ hk] at hm
    exact hm
  intro h₄
  obtain ⟨q,hq,hi⟩ := e.test S' (e.face a) hr.full hj hn (e.order_zero.trans h₄)
  exact ⟨l*q,mul_ne_zero hl hq,Test.rescale (z := 0) (d := w) (by simpa using hi) hs' hl hw⟩

end J2.OuterFour
