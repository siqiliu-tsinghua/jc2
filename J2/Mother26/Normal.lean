module

public import J2.Mother26.Window
public import J2.CommonRow.Index
public import J2.CommonRow.Weierstrass
public import J2.FourSix.Corrections

/-! # The common index and the cubic relation at the twenty-sixfold root -/

@[expose] public section
noncomputable section
namespace J2.Mother26
open MvPolynomial Residue Poles CommonRow

variable {K : Type*} [Field K] {P Q E : Plane K} {f : Polynomial K}
    {a b d J l : K} {i k n : ℕ}

open FourSix (remove shifted_border)

namespace Frame
variable (h : Frame P Q f a J)
include h

theorem adjustQ (c : K) (hq : 0 < k) (he : 48 = k+n*32) :
    Frame P (Q-x K^k*(C c*P^n)) f a J := by
  refine ⟨⟨h.left,h.right,h.coprime,h.dp,h.bound,h.monic,h.degree,h.clock,
    h.first,(shifted_border hq _ _).trans h.second,h.jn,?_⟩,
    h.unit,h.root,h.axis,h.leftHigh,h.rightHigh.sub ?_,h.leftLow,h.rightLow.sub ?_⟩
  · change localJac 32 48 _ _ = _
    rw [remove (by omega)]
    exact h.equation
  · apply (((bound_x K (dir 1 1)).pow k).mul ((h.leftHigh.pow n).C_mul c)).mono
    rw [dir_zero,dir_one]
    omega
  apply (((bound_x K (inward 3 1)).pow k).mul ((h.leftLow.pow n).C_mul c)).mono
  rw [inward_zero]
  omega

theorem adjustP (c : K) : Frame (P-x K^32*C c) Q f a J := by
  refine ⟨⟨h.left,h.right,h.coprime,h.dp,h.bound,h.monic,h.degree,h.clock,
    (shifted_border (by decide : 0 < 32) _ _).trans h.first,h.second,h.jn,?_⟩,
    h.unit,h.root,h.axis,h.leftHigh.sub ?_,h.rightHigh,h.leftLow.sub ?_,h.rightLow⟩
  · have ht := remove (P := Q) (Q := P) (n := 0) (q := 32) (E := 48) (F := 32)
      (by decide) c
    rw [pow_zero,mul_one] at ht
    change localJac 32 48 _ _ = _
    rw [localJac_swap,ht,← localJac_swap]
    exact h.equation
  · exact (((bound_x K _).pow _).mul (bound_C _ _)).mono (by decide)
  exact ((bound_x K _).pow _).mul (bound_C _ _)

variable [CharZero K] [IsAlgClosed K]

theorem forced (hi : Index 2 3 16 78 P Q f i) : i = 72 := by
  obtain ⟨H,z,s⟩ := h.resolve
  have he := hi.exact_of_split h.root .refl (h.chart h.root (by decide))
    s.tie s.cut s.split (w := z) (by rw [s.root]; decide)
    (by rw [s.root]; decide) (by rw [s.root]; decide)
  omega

theorem normalize : ∃ U V E : Plane K, ∃ l : K, Frame U V f a J ∧
    V^2-U^3 = x K^64*(C l*U)+x K^72*E ∧ border E ≠ 0 ∧
    (border E).rootMultiplicity 0 = 9 ∧ (border E).rootMultiplicity a = 39 := by
  obtain ⟨i,hi⟩ := CommonRow.index h.toFace (z := a)
    (by rw [h.root]; decide) (by rw [h.root]; decide)
  obtain rfl := h.forced hi
  obtain ⟨F,g,e,u,hu⟩ := hi.witness
  have hs := hu.orders (by decide) 0
  have hr := hu.orders (by decide) a
  rw [h.axis] at hs
  rw [h.root] at hr
  obtain ⟨W,hW,hg⟩ := u.eq
  obtain ⟨α,β,γ,δ,ε,he⟩ := e.weierstrass 16 P Q
  have hh := ((h.adjustQ (-α) (n := 1) (k := 16) (by decide) rfl).adjustQ (-β)
    (n := 0) (k := 48) (by decide) rfl).adjustP (-γ)
  refine ⟨_,_,W-x K^24*C ε,-δ,hh,?_,?_⟩
  · rw [he] at hW
    simp only [map_neg]
    linear_combination hW
  rw [map_sub,map_mul,map_pow,border_x,zero_pow (by decide : 24 ≠ 0),zero_mul,sub_zero,hg]
  exact ⟨u.ne,by omega,by omega⟩

end Frame

end J2.Mother26
