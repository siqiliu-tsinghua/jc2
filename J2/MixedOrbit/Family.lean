module

public import J2.MixedOrbit.Weights
public import J2.Good.Family

/-! # Specialize thirteen scalar and polynomial entries while preserving a nonzero member -/

@[expose] public section
noncomputable section
namespace J2.MixedOrbit
open Polynomial OuterFour

variable {K : Type*} [Field K] {H f g u v h N M T : K[X]} {z J r a b c d k w t : K}
variable {o i : Fixed K} {s : Family K} {m : Moving K} {p : K}

open Good IsLocalRing

variable {O : ValuationSubring K} {S : Family (ResidueField O)} {z' : ResidueField O}
    {o' i' : Fixed (ResidueField O)} {m' : Moving (ResidueField O)}

structure Motion (O : ValuationSubring K) (m : Moving K) (m' : Moving (ResidueField O)) : Prop where
  b : Red O m.b m'.b
  d : Red O m.d m'.d
  k : Red O m.k m'.k

structure Reduction (O : ValuationSubring K) (s : Family K) (S : Family (ResidueField O)) : Prop where
  outer : Motion O s.outer S.outer
  inner : Motion O s.inner S.inner
  time : Red O s.time S.time
  lin : RedPoly O s.lin S.lin
  first : RedPoly O s.first S.first
  rest : RedPoly O s.rest S.rest
  second : RedPoly O s.second S.second
  cubic : RedPoly O s.cubic S.cubic
  third : RedPoly O s.third S.third

theorem lift [IsAlgClosed K] (O : ValuationSubring K) (s : Family K) (hk : s.outer.k = 1) :
    ∃ (l : K) (S : Family (ResidueField O)), Reduction O (s.scaled l) S ∧ ¬S.Vanish := by
  let p : Fin 13 → K[X] := ![C s.outer.b,C s.outer.d,C s.outer.k,C s.inner.b,C s.inner.d,
    C s.inner.k,C s.time,s.lin,s.first,s.rest,s.second,s.cubic,s.third]
  let q : Fin 13 → ℕ := ![1,1,1,1,1,1,1,1,1,2,2,3,3]
  obtain ⟨l,F,_,hf,j,hj⟩ :=
    weighted_family O p q (by decide) ⟨2,show C s.outer.k ≠ 0 by rw [hk,map_one]; exact one_ne_zero⟩
  have h0 : RedPoly O (C (l^1)*C s.outer.b) (F 0) := hf 0
  have h1 : RedPoly O (C (l^1)*C s.outer.d) (F 1) := hf 1
  have h2 : RedPoly O (C (l^1)*C s.outer.k) (F 2) := hf 2
  have h3 : RedPoly O (C (l^1)*C s.inner.b) (F 3) := hf 3
  have h4 : RedPoly O (C (l^1)*C s.inner.d) (F 4) := hf 4
  have h5 : RedPoly O (C (l^1)*C s.inner.k) (F 5) := hf 5
  have h6 : RedPoly O (C (l^1)*C s.time) (F 6) := hf 6
  have h7 : RedPoly O (C (l^1)*s.lin) (F 7) := hf 7
  have h8 : RedPoly O (C (l^1)*s.first) (F 8) := hf 8
  rw [pow_one,← map_mul] at h0 h1 h2 h3 h4 h5 h6
  rw [pow_one] at h7 h8
  refine ⟨l,⟨⟨(F 0).coeff 0,(F 1).coeff 0,(F 2).coeff 0⟩,
      ⟨(F 3).coeff 0,(F 4).coeff 0,(F 5).coeff 0⟩,(F 6).coeff 0,F 7,F 8,F 9,F 10,F 11,F 12⟩,
    ⟨⟨h0.of_const.1,h1.of_const.1,h2.of_const.1⟩,⟨h3.of_const.1,h4.of_const.1,h5.of_const.1⟩,
      h6.of_const.1,h7,h8,hf 9,hf 10,hf 11,hf 12⟩,?_⟩
  rintro ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12⟩
  apply hj
  fin_cases j
  · exact h0.of_const.2.trans ((congrArg C e0).trans (map_zero _))
  · exact h1.of_const.2.trans ((congrArg C e1).trans (map_zero _))
  · exact h2.of_const.2.trans ((congrArg C e2).trans (map_zero _))
  · exact h3.of_const.2.trans ((congrArg C e3).trans (map_zero _))
  · exact h4.of_const.2.trans ((congrArg C e4).trans (map_zero _))
  · exact h5.of_const.2.trans ((congrArg C e5).trans (map_zero _))
  · exact h6.of_const.2.trans ((congrArg C e6).trans (map_zero _))
  · exact e7
  · exact e8
  · exact e9
  · exact e10
  · exact e11
  · exact e12

end J2.MixedOrbit
