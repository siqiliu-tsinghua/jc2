module

public import J2.CubicOrbit.Special

/-! # The fourfold pair with three simple pairs is impossible -/

@[expose] public section
noncomputable section
namespace J2.CubicOrbit
open Polynomial GD OuterFour

open Good IsLocalRing J2.Dense

variable {K : Type*} [Field K] {H G L u N M V : K[X]}
    {t k r a b c d w : K} {O : ValuationSubring K}

theorem no_lift [IsAlgClosed K] [CharP (ResidueField O) 61]
    {x : ResidueField O} (hx : val x Data.modulus = 0) (hh : RedPoly O H (Data.cubic x))
    (g : Truncation ((X-1)^4*H) u ((X-1)^2*H*V) N M t 1 r a b c d w)
    (dv : V.natDegree ≤ 10) : False := by
  let p : Fin 8 → K[X] := ![C 1,C t,C b,C d,u,N,V,M]
  let q : Fin 8 → ℕ := ![1,1,1,1,1,1,2,2]
  obtain ⟨l,F,_,hf,i,hi⟩ :=
    weighted_family O p q (by decide) ⟨0,show C (1:K) ≠ 0 by simp⟩
  have h₀ : RedPoly O (C l) (F 0) := by
    simpa [p,q] using hf 0
  have h₁ : RedPoly O (C (l*t)) (F 1) := by
    simpa [p,q] using hf 1
  have h₂ : RedPoly O (C (l*b)) (F 2) := by
    simpa [p,q] using hf 2
  have h₃ : RedPoly O (C (l*d)) (F 3) := by
    simpa [p,q] using hf 3
  have h₄ : RedPoly O (C l*u) (F 4) := by simpa [p,q] using hf 4
  have h₅ : RedPoly O (C l*N) (F 5) := by simpa [p,q] using hf 5
  have h₆ : RedPoly O (C (l^2)*V) (F 6) := hf 6
  have h₇ : RedPoly O (C (l^2)*M) (F 7) := hf 7
  have gs := g.weight l
  rw [mul_one,show C (l^2)*((X-1)^2*H*V) = (X-1)^2*H*(C (l^2)*V) by ring] at gs
  obtain ⟨e₀,e₁,e₂,e₃,e₄,e₅,e₆,e₇⟩ :=
    reduced_zero hx hh gs ((natDegree_C_mul_le ..).trans dv) h₀.of_const.1 h₁.of_const.1
      h₂.of_const.1 h₃.of_const.1 h₄ h₅ h₆ h₇
  apply hi
  fin_cases i
  · exact h₀.of_const.2.trans (by rw [e₀,map_zero])
  · exact h₁.of_const.2.trans (by rw [e₁,map_zero])
  · exact h₂.of_const.2.trans (by rw [e₂,map_zero])
  · exact h₃.of_const.2.trans (by rw [e₃,map_zero])
  · exact e₄
  · exact e₅
  · exact e₆
  exact e₇

variable {f v h : K[X]} {J : K}

theorem factor (g : Problem 0 H f u v h t J) :
    ∃ V, v = (X-1)^2*H*V ∧ V.natDegree ≤ 10 := by
  have hf : f = (X-1)^4*H := by simpa [OuterFour.face] using g.face_eq
  have hd : (X-1)^4*H ∣ v*(X-1)^2 := by simpa [hf,cover] using g.pole
  have hy : (X-1:K[X]) ≠ 0 := by simpa using (X_sub_C_ne_zero (1:K))
  obtain ⟨V,hv⟩ := hd
  have he : v = (X-1)^2*H*V := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hy)
    rw [hv]; ring
  refine ⟨V,he,?_⟩
  by_cases hn : V = 0
  · simp [hn]
  have hc := g.system.dv
  have hH : H.natDegree = 3 := g.mother.degree
  have hl := g.mother.monic.ne_zero
  rw [he,natDegree_mul (mul_ne_zero (pow_ne_zero 2 hy) hl) hn,
    natDegree_mul (pow_ne_zero 2 hy) hl,hH,natDegree_pow,
    show (X-1:K[X]).natDegree = 1 by simpa using natDegree_X_sub_C (1:K)] at hc
  omega

theorem impossible [IsAlgClosed K] [CharZero K] (g : Problem 0 H f u v h t J) : False := by
  obtain ⟨O,hO⟩ := over_prime K (by decide : Nat.Prime 61)
  obtain ⟨x,hx,hh⟩ := projection (O := O) (H := H) g.mother
  obtain ⟨N,M,r,a,b,c,d,w,hs⟩ := g.truncate
  obtain ⟨V,hv,dv⟩ := factor g
  have hf : f = (X-1)^4*H := by simpa [OuterFour.face] using g.face_eq
  rw [hf,hv] at hs
  exact no_lift hx hh hs dv

end J2.CubicOrbit
