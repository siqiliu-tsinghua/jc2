module

public import J2.Fourteen392.PlaceResult
public import J2.Check.Lanes.QuotientSeries

/-! # 第二个角的四种取值 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392.Place
open Polynomial Orbit360 Check.Horner Check.Packed Check.Lanes.Quotient

variable {K : Type*} [Field K] [CharP K 29] {a b z w j t η x : K}

def quartic : List ℤ := [4,8,22,2]

def turn : ℕ → List ℤ
  | 0 => [0,1]
  | 1 => [27,8,20,3]
  | 2 => [15,16,1,3]
  | _ => [14,4,8,23]

def constantJ : List ℤ := [23,16,6,5]

theorem quartic_zero (h : angle z = 0) : monicVal z quartic = 0 := by
  have hp := CharP.cast_eq_zero K 29
  norm_num [quartic,monicVal,angle] at hp h ⊢
  linear_combination 15*h - (z^4+2*z^3+7*z^2+8*z+4)*hp

theorem constantJ_eq (h : 160*j = angleJ z) : j = val z constantJ := by
  have hp := CharP.cast_eq_zero K 29
  norm_num [constantJ,val,angleJ] at hp h ⊢
  linear_combination 2*h+(22925+21970*z+6234*z^2+3251*z^3-11*j)*hp

set_option maxHeartbeats 1400000 in
theorem rotation (hz : angle z = 0) (hw : angle w = 0) :
    ∃ i < 4, w = val z (turn i) := by
  have hp := CharP.cast_eq_zero K 29
  have hf := quartic_zero hz
  have hg := quartic_zero hw
  have he : (w-val z (turn 0))*(w-val z (turn 1))*
      (w-val z (turn 2))*(w-val z (turn 3)) = 0 := by
    norm_num [-mul_eq_zero,turn,val,quartic,monicVal] at hp hf hg ⊢
    linear_combination (4*z^6 + 25*z^5*w + 5*z^5 + 24*z^4*w + 6*z^4 + 21*z^3*w + 5*z^3 + 2*z^2*w^2 + 14*z^2*w + 11*z^2 + 10*z*w^2 + 13*z + 18*w^2 + 16*w + 28)*hf + hg +
      (7*z^10 - 8*z^9*w + 52*z^9 - 55*z^8*w + 88*z^8 - 118*z^7*w + 393*z^7 + 5*z^6*w^2 - 446*z^6*w + 522*z^6 + 20*z^5*w^2 - 585*z^5*w + 663*z^5 + 27*z^4*w^2 - 752*z^4*w + 743*z^4 - z^3*w^3 + 53*z^3*w^2 - 804*z^3*w + 392*z^3 - z^2*w^3 + 25*z^2*w^2 - 458*z^2*w + 296*z^2 - z*w^3 + 32*z*w^2 - 361*z*w + 186*z - 2*w^3 + 31*w^2 - 198*w - 4)*hp
  simp only [mul_eq_zero,sub_eq_zero] at he
  rcases he with ((h|h)|h)|h
  · exact ⟨0,by decide,h⟩
  · exact ⟨1,by decide,h⟩
  · exact ⟨2,by decide,h⟩
  · exact ⟨3,by decide,h⟩

end J2.Fourteen392.Place
