module

public import J2.ThreeSixes.Square
public import J2.FourSix.Corrections

/-! # Output corrections within both width bounds -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixes
open MvPolynomial Residue Poles CommonRow

variable {K : Type*} [Field K] [CharZero K] {P Q R U V W A B H S T G E L : Plane K}
    {f g p q : Polynomial K} {z w t d a b c j J : K} {i k m n l : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

open FourSix (remove shifted_border)

namespace Frame
variable (h : Frame P Q f J z a d)
include h

omit [CharZero K] in
theorem adjustQ (c : K) (hq : 0 < k) (he : 30 = k+n*20) :
    Frame P (Q-x K^k*(C c*P^n)) f J z a d := by
  have hl := h.face
  refine ⟨⟨hl.left,hl.right,hl.coprime,hl.dp,hl.bound,hl.monic,hl.degree,hl.clock,
    hl.first,(shifted_border hq _ _).trans hl.second,hl.jn,?_⟩,
    h.roots,h.left,h.right.sub ?_,h.low,?_⟩
  · change localJac 20 30 _ _ = _
    rw [remove (by omega)]
    exact hl.equation
  · exact ((Rim.x_power k d).mul ((h.left.power n).C_mul c)).weaken he.ge
  rw [map_sub,map_mul,map_mul,map_pow,map_pow,
    show tilt (-a) (x K) = x K from subst_x _ _,
    show tilt (-a) (C c) = C c from subst_C _ _ _]
  apply h.high.sub
  apply (((bound_x K (inward 2 1)).pow k).mul ((h.low.pow n).C_mul c)).mono
  rw [inward_zero];omega

omit [CharZero K] in
theorem adjustP (c : K) : Frame (P-x K^20*C c) Q f J z a d := by
  have hl := h.face
  refine ⟨⟨hl.left,hl.right,hl.coprime,hl.dp,hl.bound,hl.monic,hl.degree,hl.clock,
    (shifted_border (by decide : 0 < 20) _ _).trans hl.first,hl.second,hl.jn,?_⟩,
    h.roots,h.left.sub ?_,h.right,?_,h.high⟩
  · have ht := remove (P := Q) (Q := P) (n := 0) (q := 20) (E := 30) (F := 20)
      (by decide) c
    rw [pow_zero,mul_one] at ht
    change localJac 20 30 _ _ = _
    rw [localJac_swap,ht,← localJac_swap]
    exact hl.equation
  · rw [mul_comm]
    exact (Rim.x_power 20 d).C_mul c
  rw [tilt,map_sub,map_mul,map_pow,subst_x,subst_C]
  exact h.low.sub ((((bound_x K _).pow _).mul (bound_C _ _)).mono (by decide))

end Frame

omit [CharZero K] in
theorem form (h : Expansion 2 3 F) (P Q : Plane K) :
    ∃ a b c d e : K, F 10 P Q = Q^2-P^3-C a*x K^10*P*Q-C b*x K^20*P^2-
      C c*x K^30*Q-C d*x K^40*P-C e*x K^60 := by
  induction h with
  | base => exact ⟨0,0,0,0,0,by simp⟩
  | @sub F u v k h hk hw α ih =>
    obtain ⟨a,b,c,d,e,hf⟩ := ih
    dsimp only
    rw [hf]
    rcases (show (k = 1 ∧ u = 1 ∧ v = 1) ∨ (k = 2 ∧ u = 2 ∧ v = 0) ∨
        (k = 3 ∧ u = 0 ∧ v = 1) ∨ (k = 4 ∧ u = 1 ∧ v = 0) ∨
        (k = 6 ∧ u = 0 ∧ v = 0) by omega) with
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact ⟨a+α,b,c,d,e,by rw [map_add];ring⟩
    · exact ⟨a,b+α,c,d,e,by rw [map_add];ring⟩
    · exact ⟨a,b,c+α,d,e,by rw [map_add];ring⟩
    · exact ⟨a,b,c,d+α,e,by rw [map_add];ring⟩
    exact ⟨a,b,c,d,e+α,by rw [map_add];ring⟩

set_option maxHeartbeats 600000 in
theorem Frame.normalize [IsAlgClosed K] (h : Frame P Q f J z a d) :
    ∃ U V E : Plane K, ∃ l : K, Frame U V f J z a d ∧
      V^2-U^3 = x K^40*(C l*U)+x K^45*E ∧
      border E ≠ 0 ∧ (border E).rootMultiplicity 0 = 3 := by
  obtain ⟨i,hi⟩ := CommonRow.index h.face (z := z)
    (by rw [h.roots.six];decide) (by rw [h.roots.six];decide)
  obtain rfl := force h.face h.roots.six h.roots.origin hi
  obtain ⟨F,g,e,u,hu⟩ := hi.witness
  have hs := hu.orders (by decide) 0
  rw [h.roots.origin] at hs
  obtain ⟨W,hW,hg⟩ := u.eq
  obtain ⟨α,β,γ,δ,ε,he⟩ := form e P Q
  let v := α/2
  let w := γ/2
  let t := -(β+v^2)/3
  let l := δ+2*v*w-3*t^2
  let m := ε+w^2+t^3+l*t
  have hh := ((h.adjustQ v (n := 1) (k := 10) (by decide) rfl).adjustQ w
    (n := 0) (k := 30) (by decide) rfl).adjustP t
  have ha : C α = 2*(C v : Plane K) := by
    rw [← map_ofNat (C : K →+* Plane K),← map_mul,show 2*v = α by unfold v;ring]
  have hb : C β = -(3*(C t : Plane K)+(C v)^2) := by
    rw [← map_ofNat (C : K →+* Plane K),← map_mul,← map_pow,← map_add,← map_neg,
      show -(3*t+v^2) = β by unfold t;ring]
  have hc : C γ = 2*(C w : Plane K) := by
    rw [← map_ofNat (C : K →+* Plane K),← map_mul,show 2*w = γ by unfold w;ring]
  refine ⟨_,_,W+x K^15*C m,l,hh,?_,?_⟩
  · rw [he,ha,hb,hc] at hW
    simp only [m,l,map_add,map_sub,map_mul,map_pow,map_ofNat]
    linear_combination hW
  rw [map_add,map_mul,map_pow,border_x,zero_pow (by decide : 15 ≠ 0),zero_mul,add_zero,hg]
  exact ⟨u.ne,by omega⟩

end J2.ThreeSixes
