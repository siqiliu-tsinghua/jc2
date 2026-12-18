module

public import J2.Twelve375.Input
public import J2.Twelve375.Central

/-! # The squared source in the two-window coordinates -/

@[expose] public section
noncomputable section
namespace J2.Twelve375
open MvPolynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q U V H R : Plane K} {z a b c J : K}
  {f : Polynomial K} {i j k m n : ℕ}

namespace Jet
variable (t : Jet K)

def shape (X Y : Plane K) :=
  Y^5 + C t.a*X^2*Y^4 + C t.b*X^3*Y^3 + C t.c*X^4*Y^2 + C t.d*X^5*Y + C t.e*X^6

theorem total : Bound ordinary t.liftY 6 := by
  have hx := bound_x K ordinary
  unfold liftY
  refine ((((((bound_y K _).mono ?_).add (((hx.pow 2).C_mul _).mono ?_)).add
    (((hx.pow 3).C_mul _).mono ?_)).add (((hx.pow 4).C_mul _).mono ?_)).add
    (((hx.pow 5).C_mul _).mono ?_)).add (((hx.pow 6).C_mul _).mono ?_) <;> decide

theorem turn_shape : turn 6 t.liftY = t.shape (x K) (y K) := by
  have hh (i : ℕ) (u : K) :
      turn 6 (C u*x K^i) = C u*(x K^i*y K^(6-i)) := by
    simpa [show (6-(i:ℤ)).toNat = 6-i by omega] using turn_term 6 i 0 u
  have hv : turn 6 (y K) = y K^5 := by simpa using turn_term 6 0 1 (1:K)
  simp only [shape,liftY,map_add,hv,hh]
  norm_num
  ring

theorem reflect (hp : Bound ordinary P 9) (hq : Bound ordinary Q 15)
    (hj : localJac 9 15 P Q = C (-J)*(x K^10*t.liftY^2)) :
    localJac 9 15 (turn 9 P) (turn 15 Q) = C J*(x K^10*(t.shape (x K) (y K))^2) := by
  have hh : Bound ordinary (C J*(x K^10*y K^1)) 12 :=
    ((((bound_x K _).pow 10).mul ((bound_y K _).pow 1)).C_mul J).mono (by decide)
  have hv := hh.turn_mul (t.total.pow 2)
  have he : turn 12 (C J*(x K^10*y K^1)) = C J*(x K^10*y K^1) := turn_term 12 10 1 J
  rw [he,t.total.turn_pow,t.turn_shape] at hv
  apply mul_left_cancel₀ (show y K ≠ 0 from X_ne_zero _)
  rw [turn_bracket hp hq,hj,show -(y K*(C (-J)*(x K^10*t.liftY^2))) =
    C J*(x K^10*y K^1)*t.liftY^2 by rw [map_neg]; ring]
  rw [show (9:ℤ)+15 = 12+(↑(2:ℕ):ℤ)*6 by decide,hv]
  ring

end Jet

theorem Input.flip (h : Input P Q f J z) (t : Jet K) :
    localJac 9 15 (t.flipped 3 P) (t.flipped 5 Q) = C (-J)*(x K^10*t.liftY^2) := by
  have hp : Bound (inward (-6) (-1)) (turn 45 P) 54 := h.slopeP.bound
  have hq : Bound (inward (-6) (-1)) (turn 75 Q) 90 := h.slopeQ.bound
  have he := reindex_inward hp hq 45 75
  rw [h.equation,show ((-1:ℤ):Plane K)*(C J*(x K^116*y K^2)) = C (-J)*(x K^116*y K^2) by
    rw [Int.cast_neg,Int.cast_one,map_neg]; ring,reindex_xy] at he
  unfold Jet.flipped
  rw [localJac_subst_y]
  change subst (x K) t.liftY (localJac ((-1:ℤ)*45+54) ((-1:ℤ)*75+90)
    (reindex (inward (-6) (-1)) 54 1 (turn 45 P))
    (reindex (inward (-6) (-1)) 90 1 (turn 75 Q))) * _ = _
  rw [he,show pderiv 1 t.liftY = 1 by simp [Jet.liftY,x,y]]
  simp only [map_mul,map_pow,subst_C,subst_x,subst_y,mul_one]
  rfl

theorem Input.source (h : Input P Q f J z) :
    let t := Jet.ofPoly f
    localJac 9 15 (t.out 3 P) (t.out 5 Q) = C J*(x K^10*(t.shape (x K) (y K))^2) := by
  intro t
  exact t.reflect (h.slopeP.reduced h.arcP) (h.slopeQ.reduced h.arcQ) (h.flip t)

end J2.Twelve375
