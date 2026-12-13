module

public import J2.Coefficients.Horizontal
public import J2.Seven.Normalize

/-! # The degree-four part of the square root and its next three coefficients -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

theorem Bound.nat_mul {K : Type*} [Field K] {P : Plane K} {w : Weight} {d : ℤ}
    (h : Bound w P d) (n : ℕ) : Bound w ((n:Plane K)*P) d := by
  rw [← map_natCast (C : K →+* Plane K)]
  exact h.C_mul _

namespace Seven

variable {K : Type*} [Field K] {P Q S T L W Z : Plane K} {α J : K}

def den (S T : Plane K) := S^2+2*(x K^5*T)
def num (S T L : Plane K) := 2*S^3+6*(x K^5*(S*T))+3*(x K^10*L)
def err (S T L : Plane K) := T^2-S*L

structure Shape (S T L W : Plane K) (α : K) : Prop where
  hs : Bound (axis 0) S 4
  ht : Bound (axis 0) T 3
  hl : Bound (axis 0) L 2
  first : border S = lin α
  mid : x K^3 ∣ T-S*W
  last : x K^3 ∣ S*W^2-L

theorem Shape.small (h : Shape S T L W α) : x K^3 ∣ err S T L := by
  obtain ⟨A,hA⟩ := h.mid
  obtain ⟨B,hB⟩ := h.last
  refine ⟨(T+S*W)*A+S*B,?_⟩
  unfold err
  linear_combination (T+S*W)*hA + S*hB

theorem cubic (S T L : Plane K) :
    num S T L^2-4*den S T^3 = -12*x K^10*S^2*err S T L + 4*x K^15*T^3 -
      36*x K^15*T*err S T L + 9*x K^20*L^2 := by
  unfold num den err; ring

theorem Shape.approx (h : Shape S T L W α) :
    x K^13 ∣ num S T L^2-4*den S T^3 := by
  obtain ⟨A,hA⟩ := h.small
  refine ⟨-12*S^2*A+4*x K^2*T^3-36*x K^5*T*A+9*x K^7*L^2,?_⟩
  rw [cubic,hA]; ring

variable [CharZero K]

theorem Frame.extract (h : Frame P Q α J) (hz : Q^2-P^3 = x K^16*Z) :
    ∃ S T L W, Shape S T L W α ∧ P = Seven.den S T := by
  have hh : Double.Square P Q (lin α) := ⟨Polynomial.separable_X_sub_C,h.first,h.second⟩
  obtain ⟨U,A,hu,ha⟩ := Double.lift hh hz (by decide : 1 ≤ 8) (by decide)
  obtain ⟨S,W,hs,h₁⟩ := cut_x U 5
  obtain ⟨L,V,hl,h₂⟩ := cut_x (S*W^2) 3
  let c : Plane K := C (2⁻¹:K)
  have hc : 2*c = 1 := by
    unfold c
    rw [← map_ofNat (C : K →+* Plane K) 2,← map_mul,mul_inv_cancel₀ (by norm_num),map_one]
  let T := S*W+x K^3*(c*(x K^2*W^2+A))
  have hp : P = Seven.den S T := by
    rw [ha,hs]
    unfold Seven.den T
    linear_combination -x K^8*(x K^2*W^2+A)*hc
  have ht : Bound (axis 0) (x K^5*T) 8 := by
    rw [show x K^5*T = c*(P-S^2) by rw [hp]; unfold Seven.den; linear_combination -x K^5*T*hc]
    exact (h.hp.sub (h₁.pow 2)).C_mul _
  exact ⟨S,T,L,W,⟨h₁,ht.unpad_x,h₂,(border_of_pad hs (by decide)).symm.trans hu,
    ⟨_,by unfold T; rw [add_sub_cancel_left]⟩,⟨_,by rw [hl,add_sub_cancel_left]⟩⟩,hp⟩

theorem Frame.reconstruct (h : Frame P Q α J) (hz : Q^2-P^3 = x K^16*Z)
    (hs : Shape S T L W α) (hp : P = den S T) : 2*Q = Seven.num S T L := by
  have hb : Bound (axis 0) (Seven.num S T L) 12 :=
    (((hs.hs.pow 3).nat_mul 2).add ((((bound_x _ _).pow 5).mul (hs.hs.mul hs.ht)).nat_mul 6)).add
      ((((bound_x _ _).pow 10).mul hs.hl).nat_mul 3)
  apply (h.hq.nat_mul 2).equal_of_dvd hb (by decide : (12:ℤ) < (13:ℕ))
  apply x_pow_cancel (P := 2*Q+Seven.num S T L)
  · have hh : border (2*Q+Seven.num S T L) = 4*lin α^3 := by
      simp [Seven.num,h.second,hs.first,map_ofNat]; ring
    rw [hh]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
  obtain ⟨D,hD⟩ := hs.approx
  rw [hp] at hz
  exact ⟨4*x K^3*Z-D,by linear_combination 4*hz - hD⟩

end Seven
end J2
