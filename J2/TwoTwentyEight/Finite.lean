module

public import J2.TwoTwentyEight.Field

/-! # A nonzero projective solution over the residue field would be necessary -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight
open Polynomial Good IsLocalRing

open Angular

structure Candidate (K : Type*) [Field K] (moving : Bool := false) where
  i : Fin 5
  j : Fin 5
  r : K
  d : K
  u : K
  v : K
  w : K
  t : K
  U : Polynomial K
  V : Polynomial K
  D : Polynomial K
  E : Polynomial K
  eqn : r^17 = ratio i j
  survives : d ≠ 0 ∨ U ≠ 0 ∨ V ≠ 0
  data : Input (model K) (mark i).z (mark i).p1 (mark i).p2
    (mark j).z (mark j).p1 (mark j).p2 r d u v w t U V D E moving

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
    {f g : Polynomial K} {J z : K}

theorem Sevens.finite {moving : Bool} (h : Sevens P Q f J) (hg : Criteria moving P Q f) :
    ∃ A : ValuationSubring K, CharP (ResidueField A) 5189 ∧ Nonempty (Candidate (ResidueField A) moving) := by
  obtain ⟨M,hm⟩ := h.factor
  obtain ⟨a,b,_,hM,A,hA,ha,hb⟩ := hm.split_place h
  obtain ⟨σ,τ,r,d,u,v,w,t,U,V,D,E,hs,hσ,ht,hτ,he,hd,input⟩ := h.finite_input hg hm
  obtain ⟨i,hi⟩ := marks A hs hσ
  obtain ⟨j,hj⟩ := marks A ht hτ
  have h₁ := redModel hM ha hb
  obtain ⟨r',hr,hr'⟩ := redRatio h₁ hi hj he
  obtain ⟨l,e,U',V',_,hd',hu,hv,hn⟩ := weighted_pair A hd U V
  unfold calibratedInput at input
  have h₀ : (model (ResidueField A)).eval 0 ≠ 0 := by
    rw [model_left,← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 5189]; decide
  have h₂ : (model (ResidueField A)).eval 1 ≠ 0 := by
    rw [model_right,← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 5189]; decide
  obtain ⟨u',v',w',t',D',E',h'⟩ := (input.scale l).reduce hm.monic h₁ hu hv
    hi.z hi.p1 hi.p2 hj.z hj.p1 hj.p2 hr hd' h₀ h₂
    (by rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 5189]; decide)
    (by rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 5189]; decide)
    (by rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 5189]; decide)
  exact ⟨A,hA,⟨i,j,r',e,u',v',w',t',U',V',D',E',hr',hn,h'⟩⟩

end J2.TwoTwentyEight
