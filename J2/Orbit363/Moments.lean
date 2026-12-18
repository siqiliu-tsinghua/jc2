module

public import J2.Orbit363.Division
public import J2.Residue.Amplitude

/-! # Reading the first four moments from the second remainder -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial Residue

variable {K : Type*} [Field K] {A B Z Y D S H T U V W F G R : K[X]}
    {J u v ν r ω θ a b c d e m n h k t l w : K}


private def step (S F : K[X]) := X*F-C (F.coeff 4)*S

private def Rem (A S R F : K[X]) (i : ℕ) : Prop :=
  F.natDegree ≤ 4 ∧ ∃ D, D.natDegree ≤ 3+i ∧ A ∣ 2*R-(S*F+D)

namespace Rows

variable (p : Rows A B S T U V W J)
include p

private theorem first : Rem A S B T 0 :=
  ⟨p.dt,U,p.du,2*S,by rw [p.eqU]; ring⟩

private theorem next {i : ℕ} (g : Rem A S R F i) : Rem A S (X*R) (step S F) (i+1) := by
  obtain ⟨hF,D,hD,G,hG⟩ := g
  have hs := p.ds
  refine ⟨?_,X*D-C (F.coeff 4)*T,?_,X*G+C (F.coeff 4),?_⟩
  · apply Nat.le_of_lt_succ
    apply GD.degree_drop _ _ (by decide)
    · unfold step
      compute_degree; omega
    rw [step,coeff_sub,coeff_X_mul,coeff_C_mul,p.cs,mul_one,sub_self]
  · have := p.dt
    compute_degree; omega
  unfold step
  linear_combination X*hG-C (F.coeff 4)*p.eqT

private theorem value_at {i : ℕ} (g : Rem A S R F i) (hi : i ≤ 3)
    (h : Amplitude A R v) : F.coeff 4 = 2*v := by
  obtain ⟨hF,D,hD,hv⟩ := g
  have hs := p.ds
  have hh : Amplitude A (2*R) (F.coeff 4) := by
    refine ⟨S*F+D,?_,?_,hv⟩
    · rw [p.da]
      apply Nat.lt_of_le_of_lt _ (by decide : 9 < 10)
      compute_degree; omega
    rw [leadingCoeff,p.da,p.ca,mul_one,coeff_add,coeff_eq_zero_of_natDegree_lt
      (show D.natDegree < 9 by omega),add_zero,
      show 10-1 = 5+4 by decide,coeff_mul_add_eq_of_natDegree_le hs.le hF,p.cs,one_mul]
  have hm := h.scale 2
  rw [map_ofNat] at hm
  exact hh.unique hm

theorem zero (h : Amplitude A B 0) : T.coeff 4 = 0 := by
  simpa using p.value_at p.first (by decide) h

theorem one (h : Amplitude A (X*B) 0) : T.coeff 3 = T.coeff 4*S.coeff 4 := by
  have he := p.value_at (p.next p.first) (by decide) h
  rw [step,coeff_sub,coeff_X_mul,coeff_C_mul,mul_zero] at he
  exact sub_eq_zero.mp he

theorem two (h : Amplitude A (X*B) 0) (h₂ : Amplitude A (X^2*B) v) :
    T.coeff 2 = T.coeff 4*S.coeff 3+2*v := by
  rw [sq,mul_assoc] at h₂
  have he := p.value_at (p.next (p.next p.first)) (by decide) h₂
  simp only [step,coeff_sub,coeff_X_mul,coeff_C_mul,p.one h,sub_self,zero_mul,sub_zero] at he
  linear_combination he

theorem three (h : Amplitude A (X*B) 0) (h₂ : Amplitude A (X^2*B) 0)
    (h₃ : Amplitude A (X^3*B) 0) : T.coeff 1 = T.coeff 4*S.coeff 2 := by
  rw [pow_succ',sq,mul_assoc,mul_assoc] at h₃
  have he := p.value_at (p.next (p.next (p.next p.first))) (by decide) h₃
  simp only [step,coeff_sub,coeff_X_mul,coeff_C_mul,p.one h,p.two h h₂,mul_zero,add_zero,
    sub_self,zero_mul,sub_zero] at he
  linear_combination he

end Rows

end J2.Orbit363
