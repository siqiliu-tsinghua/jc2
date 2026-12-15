module

public import J2.ElevenFive.Scale
public import J2.Good.Family
public import J2.GD.Jet.Agree

/-! # The reversed differential system over an arbitrary commutative ring -/

@[expose] public section
noncomputable section
namespace J2.ElevenFive
open Polynomial GD Good

variable {R S : Type*} [CommRing R] [CommRing S]
    {f g p N Z W : R[X]} {c d a b : R} {i j k m n : ℕ}

def top (f : R[X]) := 12*f-X*derivative f

def right (f p N : R[X]) (c : R) := (N+2*C c*X^26)*p + C c^2*X^27*top f

def obstruction (f p Z : R[X]) (c d : R) :=
  7*(p+C c*X*top f)^2-6*C c*X*f*(2*p+C c*X*top f)+6*C d*X*f*top f -
    3*(21*f*Z-bracket 3 1 f Z)

structure System (f p N Z W : R[X]) (c d : R) : Prop where
  f0 : f.coeff 0 = 1
  df : f.natDegree ≤ 11
  dp : p.natDegree ≤ 12
  dn : N.natDegree ≤ 25
  dz : Z.natDegree ≤ 13
  dw : W.natDegree ≤ 26
  first : -bracket 7 3 f N = 7*(X^25*p)
  center : X^25*Z + f*W = right f p N c
  low : Agree 8 (obstruction f p Z c d) 0

namespace System

theorem right_map (φ : R →+* S) :
    (right f p N c).map φ = right (f.map φ) (p.map φ) (N.map φ) (φ c) := by
  simp only [right,top,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_ofNat,
    Polynomial.map_add,Polynomial.map_pow,map_X,map_C,derivative_map]

theorem obs_map (φ : R →+* S) :
    (obstruction f p Z c d).map φ = obstruction (f.map φ) (p.map φ) (Z.map φ) (φ c) (φ d) := by
  simp only [obstruction,top,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_ofNat,
    Polynomial.map_add,Polynomial.map_pow,map_X,map_C,derivative_map,bracket_map]

theorem map (h : System f p N Z W c d) (φ : R →+* S) :
    System (f.map φ) (p.map φ) (N.map φ) (Z.map φ) (W.map φ) (φ c) (φ d) := by
  refine ⟨by simp [coeff_map,h.f0],natDegree_map_le.trans h.df,natDegree_map_le.trans h.dp,
    natDegree_map_le.trans h.dn,natDegree_map_le.trans h.dz,natDegree_map_le.trans h.dw,?_,?_,?_⟩
  · simpa only [Polynomial.map_neg,Polynomial.map_mul,Polynomial.map_ofNat,
      Polynomial.map_pow,map_X,bracket_map] using congrArg (Polynomial.map φ) h.first
  · simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_X,right_map]
      using congrArg (Polynomial.map φ) h.center
  · simpa only [obs_map,Polynomial.map_zero] using h.low.map φ

theorem of_map (φ : R →+* S) (hi : Function.Injective φ)
    (h : System (f.map φ) (p.map φ) (N.map φ) (Z.map φ) (W.map φ) (φ c) (φ d)) :
    System f p N Z W c d := by
  refine ⟨hi (by rw [← coeff_map,h.f0,map_one]),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← natDegree_map_eq_of_injective hi f]; exact h.df
  · rw [← natDegree_map_eq_of_injective hi p]; exact h.dp
  · rw [← natDegree_map_eq_of_injective hi N]; exact h.dn
  · rw [← natDegree_map_eq_of_injective hi Z]; exact h.dz
  · rw [← natDegree_map_eq_of_injective hi W]; exact h.dw
  · apply Polynomial.map_injective φ hi
    rw [Polynomial.map_neg,← bracket_map,Polynomial.map_mul,Polynomial.map_ofNat,
      Polynomial.map_mul,Polynomial.map_pow,map_X,h.first]
  · apply Polynomial.map_injective φ hi
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_X,Polynomial.map_mul,
      right_map,h.center]
  · apply Agree.of_map φ hi
    rw [obs_map,Polynomial.map_zero]
    exact h.low

end System

theorem Packet.system {K : Type*} [Field K] {f p N Z W : K[X]} {c d : K}
    (h : Packet f p N Z W c d) (hf : f.coeff 0 = 1) : System f p N Z W c d := by
  exact ⟨hf,h.df,h.dp,h.dn,h.dz,h.dw,h.first,h.center,by rw [Agree,sub_zero]; exact h.low⟩

end J2.ElevenFive
