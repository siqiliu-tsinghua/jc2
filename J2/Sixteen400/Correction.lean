module

public import J2.Sixteen400.Separate

/-! # The first weighted residue and the source share the same numerator -/

@[expose] public section
noncomputable section
namespace J2.Sixteen400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

variable [CharZero K]

omit [CharZero K] in
theorem clock (hf : f ≠ 0) (hw : f^6*W = 3*p)
    (he : 12*f^3*derivative p - derivative (f^3)*(34*p) = 3*C J*f^8) :
    6*(2*f*derivative W-5*derivative f*W) = 9*C J := by
  apply mul_left_cancel₀ (pow_ne_zero 8 hf)
  have hh := congrArg (derivative (R := K)) hw
  simp only [derivative_mul,derivative_pow,derivative_ofNat] at he hh
  norm_num [map_ofNat] at he hh
  linear_combination 3*he+12*f^3*hh-102*f^2*derivative f*hw

theorem signal (he : 6*(2*f*derivative W-5*derivative f*W) = 9*C J) (hj : J ≠ 0)
    (z : K) (hz : f.eval z = 0) : W.eval z ≠ 0 := by
  intro hw
  have hh := congrArg (eval z) he
  norm_num [hz,hw,hj] at hh

variable [IsAlgClosed K]

structure Correction (P Q : Plane K) (f W p : K[X]) (J : K) : Prop where
  source : 6*(2*f*derivative W-5*derivative f*W) = 9*C J
  square : f^2 ∣ 2*p^2+W
  ratio : ∃ L D : Plane K, 3*Q-P*L = x K^7*D ∧ border D = f*p

theorem correction (h : Poles.Face 3 4 4 14 16 P Q f J)
    (hz : f.rootMultiplicity 0 = 1)
    (hs : ∀ z : K, 0 < f.rootMultiplicity z → f.rootMultiplicity z = 1) :
    ∃ W p : K[X], Correction P Q f W p J := by
  obtain ⟨T,U,ht,hp⟩ := lift h hs
  obtain ⟨d,A,B,H,he,hd⟩ := row h hz
  have hn := ht.trans_ne h.monic.ne_zero
  obtain ⟨V,Z,G,S,hR,hZ,hG,hS⟩ := defect hn (by simp [ht,h.second]) hp he
  rw [ht] at hS
  have hc := clock h.monic.ne_zero hS hd
  obtain ⟨I,Y,hy,hY⟩ := separate ⟨hn,by rw [ht];exact hs⟩
    (by rw [ht];exact signal hc h.jn) hG
  rw [ht] at hY
  refine ⟨_,_,hc,hY,3*T+3*MvPolynomial.C d*x K^4+x K^5*I,
    T*Y+x K*A*T^2+x K^3*(Z-U*I),?_,by simp [ht]⟩
  linear_combination 3*hR+x K^5*hZ-(3*T+x K^5*I)*hp+x K^5*T*hy

end J2.Sixteen400
