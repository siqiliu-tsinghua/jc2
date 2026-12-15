module

public import J2.FivePair.Convolution

/-! # The finite third-order coefficient identities for the two powers -/

@[expose] public section
noncomputable section
namespace J2.FivePair
open Polynomial GD

variable {K : Type*} [Field K] {A B D N U V T R f g s l W : K[X]}
    {a b c d e J u v t k w : K} {m n p q r i : ℕ}


variable [CharZero K]

namespace Tail

variable (h : Tail f U s V W u J k)
include h

theorem read_first (hg : TwoEighty.Five A B f g u J) (hj : J ≠ 0)
    (hn : Normalized f a c d e t) (hu : U.natDegree ≤ 21)
    (hm : Residue.Amplitude (A^2) (X*(B*U)) (4*v)) :
    3*J*v = u*(10*(t^2/4)*V.coeff 0+4*k*(phaseOne a c d e*t^9)) := by
  obtain ⟨l,hl⟩ := jet_exists (f := f) 1 3 (by decide : 0 < 4) hg.jet.base
  have hd : (B*U).natDegree ≤ 46 := natDegree_mul_le.trans (by rw [hg.db]; omega)
  have hd' : (X*(B*U)).natDegree ≤ 47 := natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  have hr : reflect 47 (X*(B*U)) =
      C (u^5*(4*u^4/(3*J)))*expand K 4 (g*W) := by
    have hx : reflect 1 (X:K[X]) = 1 := by
      simpa only [pow_one,revAt_le (le_refl 1),Nat.sub_self,pow_zero] using
        (reflect_monomial (R := K) 1 1)
    rw [show 47 = 1+46 from rfl,reflect_mul _ _ natDegree_X.le hd,hx,one_mul,
      show 46 = 5*5+21 from rfl,reflect_mul _ _ hg.db.le hu,hg.large.eqn,h.reflected,
      mul_mul_mul_comm,map_mul,map_mul]
  have hx := hm.compressed (by rw [natDegree_pow,hg.da]) hd' (by decide) (by decide : 0 < 2)
    rfl (by decide) (pow_ne_zero _ (pow_ne_zero _ hg.unit)) (hg.small.pow hg.da.le 2).eqn
    hr (h.first_weight hg.jet hl)
  rw [h.fourth hn hl] at hx
  have hv := hg.unit
  field_simp at hx
  linear_combination hx/4

theorem read_second (hg : TwoEighty.Five A B f g u J) (hj : J ≠ 0)
    (hn : Normalized f a c d e t) (hu : U.natDegree ≤ 21)
    (hm : Residue.Amplitude (A^4) (A*B^2*U) 0) :
    4*(c*t^3/2)*V.coeff 0+2*k*(phaseTwo a c d e*t^10) = 0 := by
  obtain ⟨l,hl⟩ := jet_exists (f := f) 2 4 (by decide : 0 < 4) hg.jet.base
  have hb : (B^2).natDegree ≤ 2*(5*5) := by rw [natDegree_pow,hg.db]
  have hd : (A*B^2).natDegree ≤ 70 := natDegree_mul_le.trans (by rw [hg.da]; omega)
  have hd' : (A*B^2*U).natDegree ≤ 91 := natDegree_mul_le.trans (by omega)
  have hr : reflect 91 (A*B^2*U) =
      C (u^4*(u^5)^2*(4*u^4/(3*J)))*expand K 4 (f*g^2*W) := by
    rw [show 91 = 70+21 from rfl,reflect_mul _ _ hd hu,show 70 = 4*5+2*(5*5) from rfl,
      reflect_mul _ _ hg.da.le hb,hg.small.eqn,(hg.large.pow hg.db.le 2).eqn,h.reflected]
    simp only [map_mul,map_pow]
    ring
  have hv := hg.unit
  have hc : u^4*(u^5)^2*(4*u^4/(3*J)) ≠ 0 :=
    mul_ne_zero (by positivity) (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hv))
      (mul_ne_zero (by norm_num) hj))
  have hx := hm.compressed (by rw [natDegree_pow,hg.da]) hd' (by decide) (by decide : 0 < 3)
    rfl (by decide) (pow_ne_zero _ (pow_ne_zero _ hg.unit)) (hg.small.pow hg.da.le 4).eqn
    hr (h.second_weight hg.jet hl)
  rw [h.half hn hl] at hx
  exact (mul_eq_zero.mp hx.symm).resolve_left (div_ne_zero hc (by positivity))

end Tail

theorem Tail.impossible (h : Tail f U s V W u J k)
    (hg : TwoEighty.Five A B f g u J) (hj : J ≠ 0)
    (hn : Normalized f a c d e t) (hu : U.natDegree ≤ 21)
    (hm : Residue.Amplitude (A^2) (X*(B*U)) (4*v))
    (hs : Residue.Amplitude (A^4) (A*B^2*U) 0)
    (hb : 5*b^3+6*b^2+20*b+120 = 0)
    (htop : w*U.coeff 21 = -4*(5+b)*u^4)
    (hamp : w*v = 3*(u*t^2/4)) : False := by
  have h₀ := h.top hj
  have h₁ := h.read_first hg hj hn hu hm
  have h₂ := h.read_second hg hj hn hu hs
  have ht : 14*w*V.coeff 0 = 3*J*(5+b) := by
    apply mul_left_cancel₀ (pow_ne_zero 4 hg.unit)
    linear_combination (w*h₀-3*J*htop)/4
  have hp : 3*J*(4+5*b)+112*k*w*t^7*phaseOne a c d e = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero hg.unit (pow_ne_zero 2 hn.tn))
    linear_combination -28*w*h₁ + 84*J*hamp - 5*u*t^2*ht
  have hq : 3*c*J*(5+b)+14*k*w*t^7*phaseTwo a c d e = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hn.tn)
    linear_combination 7*w*h₂-c*t^3*ht
  apply (hn.equations hg).1.obstruct hn.en hb
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (3:K) ≠ 0) hj)
  linear_combination phaseTwo a c d e*hp-8*phaseOne a c d e*hq

end J2.FivePair
