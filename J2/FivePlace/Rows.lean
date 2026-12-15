module

public import J2.FivePlace.Factors
public import J2.FivePair.Moments

/-! # The three required moment rows at the extra finite place -/

@[expose] public section
noncomputable section
namespace J2.FivePlace
open Polynomial Residue Moment Light Poles

variable {K : Type*} [Field K] {P Q : Plane K} {p : Polynomial K} {j : ℕ} {z : K}

structure Common (P Q : Plane K) (p : Polynomial K) : Prop where
  first : Box P 16 48
  second : Box Q 20 60
  unit : (slice P 48).eval 0 = 1
  early : p.coeff 1 = 0
  left : Deep 3 48 (translateY p (Moment.turn 16 48 P))
  right : Deep 3 60 (translateY p (Moment.turn 20 60 Q))

namespace Common

variable (h : Common P Q p)
include h

theorem fifth (hj : j < 2) : AtIndex P (y K^j*Q) 48 256 5 0 := by
  obtain ⟨B,R,hR,_,he⟩ := MomentLimit.cutoff h.first h.second h.unit (by decide) (by decide)
    rfl h.left h.right (e := 4) rfl (j := j) (l := j+13) (by omega) (by omega)
    (i := 5) (by decide) (by decide : 5 < 256)
  exact ⟨B,R,hR,he⟩

theorem ninth (hj : j < 2) : AtIndex (P^2) (y K^j*Q^2) 96 256 9 0 := by
  have hp : Deep 3 (2*48) (translateY p (Moment.turn (2*16) (2*48) (P^2))) := by
    rw [h.first.turn_pow,map_pow]; exact h.left.pow 2
  have hq : Deep 3 (2*60) (translateY p (Moment.turn (2*20) (2*60) (Q^2))) := by
    rw [h.second.turn_pow,map_pow]; exact h.right.pow 2
  obtain ⟨B,R,hR,_,he⟩ := MomentLimit.cutoff (h.first.pow 2) (h.second.pow 2)
    (by rw [h.first.right.slice_pow,eval_pow,h.unit,one_pow]) (by decide) (by decide)
    rfl hp hq (e := 8) rfl (j := j) (l := j+25) (by omega) (by omega)
    (i := 9) (by decide) (by decide : 9 < 256)
  exact ⟨B,R,hR,he⟩

theorem linear_piece (hj : j < 4) :
    ∃ B R, Piece P (Moment.linear (p.eval 0)*y K^j*Q) B R 48 256 ∧
      border B = border P ∧ entry R 6 47 = 0 := by
  have hv : Deep 3 (2+60)
      (translateY p (Moment.turn (1+20) (0+60) (Moment.linear (p.eval 0)*Q))) := by
    rw [(linear_box _).turn_mul h.second,map_mul]
    exact (linear_depth h.early).mul h.right
  rw [mul_assoc,mul_left_comm (Moment.linear _)]
  exact MomentLimit.cutoff h.first ((linear_box _).mul h.second) h.unit
    (by decide) (by decide) rfl h.left hv (e := 5) rfl (l := j+13)
    (by omega) (by omega) (by decide) (by decide)

theorem sixth (hj : j < 5) : Test P Q 48 256 6 j := by
  rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|hlt
  · have hv : Deep 3 (3+60) (translateY p
        (Moment.turn (1+20) (4+60) (quartic p*Q))) := by
      rw [(quartic_box _).turn_mul h.second,map_mul]
      exact (quartic_depth h.early).mul h.right
    obtain ⟨B,R,hR,_,he⟩ := MomentLimit.cutoff h.first ((quartic_box _).mul h.second) h.unit
      (by decide) (by decide) rfl h.left hv (e := 5) rfl (j := 0) (l := 17)
      rfl (by decide) (i := 6) (by decide) (by decide : 6 < 256)
    rw [pow_zero,one_mul] at hR
    exact ⟨_,0,by rw [quartic_border,map_zero,zero_mul,sub_zero],fun _ => rfl,B,R,hR,he⟩
  obtain ⟨B,R,hR,_,he⟩ := h.linear_piece hlt
  exact ⟨_,0,by simp [Moment.linear],fun _ => rfl,B,R,hR,he⟩

theorem tests : FivePair.Tests P Q :=
  ⟨fun _ => h.fifth,fun _ => h.sixth,fun _ => h.ninth⟩

end Common

end J2.FivePlace
