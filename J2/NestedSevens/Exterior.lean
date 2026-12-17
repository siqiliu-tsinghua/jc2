module

public import J2.NestedSevens.Ready
public import J2.Poles.Outer

/-! # Two exterior divisibilities force every positive reverse group to have full size -/

@[expose] public section
noncomputable section
namespace J2.NestedSevens
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] {P Q H T U V W : Plane K} {f g : K[X]} {J z w v : K}

theorem bracket (P Q : Plane K) (v : K) :
    localJac 28 84 P (tail v P Q) = MvPolynomial.C (2:K)*Q*localJac 28 42 P Q := by
  have ht := localJac_pad (by decide : (28:ℤ) ≤ 84) 28 P P
  rw [show localJac 28 28 P P = 0 by unfold localJac; ring,mul_zero] at ht
  have hc : localJac 28 84 P (x K^56*P) = 0 := ht
  rw [tail,localJac_sub,localJac_C_mul,hc,mul_zero,sub_zero]
  have he := localJac_cancel (s := 3) (r := 2) (E := 28) (F := 42) (T := 84)
    (by decide) (by decide) 1 P Q
  norm_num at he
  rwa [mul_assoc]

namespace Ready

variable (h : Ready P Q f J z v)
include h

theorem vertex : idx 0 28 ∈ P.support := by
  apply MvPolynomial.mem_support_iff.mpr
  have hd : (f^2).natDegree = 28 := by rw [natDegree_pow,h.degree]
  rw [← border_coeff,h.first,← hd,coeff_natDegree,(h.monic.pow 2).leadingCoeff]
  exact one_ne_zero

theorem tall : Tall P 28 7 (f^2) := by
  have hn := pow_ne_zero 2 h.monic.ne_zero
  have hd : (f^2).natDegree = 28 := by rw [natDegree_pow,h.degree]
  have ht : (f^2).rootMultiplicity 0 = 14 := by rw [order_pow h.monic.ne_zero,h.first_site]
  exact ⟨by decide,by decide,layer_border h.first hn _,
    not_full_of_order hn (z := 0) (by rw [ht]; decide) (by rw [ht,hd]; decide),by rw [hd]; decide⟩

theorem source :
    localJac 28 84 P (tail v P Q) = x K^63*(MvPolynomial.C (2*J)*Q) := by
  have he : localJac 28 42 P Q = MvPolynomial.C J*x K^63 := h.equation
  rw [bracket,he,map_mul]
  ring

variable [CharZero K] [IsAlgClosed K]

theorem outer : Guides P 28 Q 42 42 ∧
    ∀ ⦃w A⦄, 0 < w 1 → w 0 ≠ 0 → w 0*28 < A → Top w P A →
      ∀ t : K, 28 ∣ (faceCol w A P).rootMultiplicity t := by
  have hq := layer_border h.second (pow_ne_zero _ h.monic.ne_zero) 42
  obtain ⟨hg,ht⟩ := h.tall.outer hq h.jn (by decide : (↑(63:ℕ):ℤ) = 28+42-7) h.equation
  have hj : 2*J ≠ 0 := mul_ne_zero (by norm_num) h.jn
  have hu : Layer 0 1 (28+84) (localJac 28 84 P (tail v P Q)) 49 (C (2*J)*f^3) := by
    rw [h.source]
    exact ((layer_border h.second (pow_ne_zero _ h.monic.ne_zero) 49).C_mul hj).pad
      (by decide : (49:ℤ) ≤ 28+84)
  have hr : RowRel 28 (49-7) (f^2) (C (2*J)*f^3) := by
    exact RowRel.C_mul (by unfold RowRel; rw [derivative_pow,derivative_pow]; norm_num; simp only [map_ofNat]; ring) _
  have hw : Guides P 28 (localJac 28 84 P (tail v P Q)) (28+84-7) (49-7) := by
    intro w a b hy ha hp hh
    rw [h.source] at hh
    obtain ⟨r,hb⟩ := top_exists w hq.top.nonzero
    have hx : Top w (x K) (w 0) :=
      top_of_homogeneous (MvPolynomial.isWeightedHomogeneous_X K w 0) (MvPolynomial.X_ne_zero _)
    rw [hh.unique ((hx.pow 63).mul (hb.C_mul hj))]
    have := hg hy ha hp hb
    omega
  obtain ⟨g,he⟩ := h.start
  have hk : Layer 0 1 84 (tail v P Q) 26 g := he.layer 84
  have hs := h.tall.guide hk hu hr hw
  refine ⟨hg,?_⟩
  intro w a hy hx ha hp t
  have h₁ := (ht hy hx ha hp t).2
  have h₂ := h.tall.divides hs hk hu hw hy hx ha hp t
  omega

end Ready

end J2.NestedSevens
