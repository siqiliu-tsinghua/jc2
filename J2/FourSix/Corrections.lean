module

public import J2.FourSix.Stride
public import J2.Approx.Nonzero

/-! # Polynomial corrections preserving the Jacobian and both ends of the frame -/

@[expose] public section
noncomputable section
namespace J2.FourSix
open MvPolynomial Residue Poles

variable {K : Type*} [Field K] {P Q U V T R : Plane K} {z b J : K} {f g : Polynomial K}
  {m n q : ℕ}

theorem remove {E F : ℤ} (h : F = q+(n:ℤ)*E) (c : K) :
    localJac E F P (Q-x K^q*(C c*P^n)) = localJac E F P Q := by
  have ht := localJac_pad (T := F) (F := (n:ℤ)*E) (by omega) E P (C c*P^n)
  rw [show (F-(n:ℤ)*E).toNat = q by omega] at ht
  rw [localJac_sub,ht,localJac_C_mul,localJac_pow,
    show localJac E E P P = 0 by unfold localJac; ring]
  ring

theorem shifted_border (hq : 0 < q) (P Q : Plane K) :
    border (P-x K^q*Q) = border P := by
  rw [map_sub,map_mul,map_pow,border_x,zero_pow hq.ne',zero_mul,sub_zero]

namespace Frame
variable (h : Frame P Q f b J)
include h

theorem adjustQ (c : K) (hq : 0 < q) (he : 78 = q+n*52) :
    Frame P (Q-x K^q*(C c*P^n)) f b J := by
  have hl := h.face
  refine ⟨⟨hl.left,hl.right,hl.coprime,hl.dp,hl.bound,hl.monic,hl.degree,hl.clock,
    hl.first,(shifted_border hq _ _).trans hl.second,hl.jn,?_⟩,
    h.root,h.mass,h.bn,h.first,h.second.sub ?_,h.low,?_⟩
  · change localJac 52 78 _ _ = _
    rw [remove (by omega)]
    exact hl.equation
  · apply (((bound_x K (dir 1 1)).pow q).mul ((h.first.pow n).C_mul c)).mono
    rw [dir_zero,dir_one]
    omega
  rw [map_sub,map_mul,map_mul,map_pow,map_pow,subst_x,subst_C]
  apply h.high.sub
  apply (((bound_x K (inward 13 1)).pow q).mul ((h.low.pow n).C_mul c)).mono
  rw [inward_zero]
  omega

theorem adjustP (c : K) : Frame (P-x K^52*C c) Q f b J := by
  have hl := h.face
  refine ⟨⟨hl.left,hl.right,hl.coprime,hl.dp,hl.bound,hl.monic,hl.degree,hl.clock,
    (shifted_border (by decide : 0 < 52) _ _).trans hl.first,hl.second,hl.jn,?_⟩,
    h.root,h.mass,h.bn,h.first.sub ?_,h.second,?_,h.high⟩
  · have ht := remove (P := Q) (Q := P) (n := 0) (q := 52) (E := 78) (F := 52)
      (by decide) c
    rw [pow_zero,mul_one] at ht
    change localJac 52 78 _ _ = _
    rw [localJac_swap,ht,← localJac_swap]
    exact hl.equation
  · exact ((bound_x K _).pow _).mul (bound_C _ _)
  rw [map_sub,map_mul,map_pow,subst_x,subst_C]
  exact h.low.sub (((bound_x K _).pow _).mul (bound_C _ _))

theorem flux : Flux P Q (Q^2-P^3) 0 J := by
  change localJac 52 156 _ _ = C (2*J)*x K^121*Q
  have hj : localJac 52 78 P Q = C J*x K^121 := h.face.equation
  have h₂ := localJac_pow 52 78 P Q 2
  have h₃ := localJac_pow 52 52 P P 3
  norm_num only [Nat.cast_ofNat,show (2:ℤ)*78 = 156 by decide,
    show (3:ℤ)*52 = 156 by decide] at h₂ h₃
  rw [localJac_sub,h₂,h₃,show localJac 52 52 P P = 0 by unfold localJac; ring,hj,
    map_mul,map_ofNat]
  ring

theorem residual (d : K) : Flux P Q (Q^2-P^3-x K^104*(C d*P)) 0 J := by
  have he := remove (P := P) (Q := Q^2-P^3) (n := 1) (q := 104) (E := 52) (F := 156)
    (by decide) d
  rw [pow_one] at he
  change localJac 52 156 _ _ = _
  rw [he]
  exact h.flux

end Frame

end J2.FourSix
