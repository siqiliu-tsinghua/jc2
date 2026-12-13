module

public import J2.TwoTwentyFour.Seventh.Lift
public import J2.Local.Unpad
public import J2.Residue.PowerEquality
public import J2.Twisted.Center

/-! # The leading quadratic coefficient after reversing the horizontal variable -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFour.Seventh
open MvPolynomial Sixfold.Last Twisted

variable {K : Type*} [Field K] {P Q : Plane K} {a : K}

def turn (m : ℤ) (P : Plane K) := reindex (dir 1 2) m 1 P

theorem turn_jac {E F : ℤ} (hp : Bound (dir 1 2) P E) (hq : Bound (dir 1 2) Q F) :
    x K*jac (turn E P) (turn F Q) = turn (E+F-2) (localJac E F P Q) := by
  have hw : dir 1 2 = inward (-2) (-1) := by funext t; simp [inward]
  unfold turn
  rw [hw] at hp hq ⊢
  have ht := reindex_inward hp hq E F
  rw [neg_one_mul,neg_one_mul,neg_add_cancel,neg_add_cancel,Int.cast_neg,Int.cast_one,
    neg_one_mul,map_neg,← sub_eq_add_neg] at ht
  rw [← neg_inj,← ht,jac,localJac,radial,radial,Int.cast_zero]
  ring

def TopSource (P Q : Plane K) (a : K) :=
  Bound (axis 1) (jac P Q) 2 ∧ slice (jac P Q) 2 = Polynomial.C a*Polynomial.X^7

theorem TopSource.move (h : TopSource P Q a) (m : Polynomial K) :
    TopSource (moveBy m P) (moveBy m Q) a := by
  have hm : jac (moveBy m P) (moveBy m Q) = subst (x K) (moveY m) (jac P Q) := by
    rw [moveBy,jac_subst,show jac (x K) (moveY m) = 1 by simp [moveY,jac,along_dy,x,y],
      mul_one]
  have hh : Bound (axis 1) (jac P Q) (↑(2:ℕ)) := h.1
  unfold TopSource
  rw [hm]
  exact ⟨hh.subst (bound_x _ _) (bound_moveY m),(hh.slice_moveY m).trans h.2⟩

theorem source (h : Normal P Q) : ∃ a : K, a ≠ 0 ∧ TopSource (turn 12 P) (turn 16 Q) a := by
  obtain ⟨j,A,B,t,c,d,hn,hA,he⟩ := h.source
  let T := C c*x K^4 - C t*x K^5 + C d*x K^3
  let R := C j*(x K^25+C B*x K^24+C A*(x K^14*(T^2+C 2*T*y K)))
  have hx (n : ℕ) : Bound (axis 1) (x K^n) 0 := ((bound_x _ _).pow n).mono (by simp [axis])
  have ht : Bound (axis 1) T 0 := (((hx 4).C_mul c).sub ((hx 5).C_mul t)).add ((hx 3).C_mul d)
  have hr : Bound (axis 1) R 1 := by
    refine Bound.C_mul (((hx 25).add ((hx 24).C_mul B)).mono (by decide) |>.add ?_) j
    refine Bound.C_mul (((hx 14).mul ?_).mono (by decide : (0:ℤ)+1 ≤ 1)) _
    exact ((ht.pow 2).mono (by decide)).add (((ht.C_mul _).mul (bound_y _ _)).mono (by decide))
  have eqn : localJac 12 16 P Q = C (j*A)*(x K^14*y K^2)+R := by
    rw [he]
    simp only [R,T,drift,map_mul,map_ofNat]
    ring
  have hh : x K*jac (turn 12 P) (turn 16 Q) = C (j*A)*(x K^8*y K^2)+turn 26 R := by
    rw [turn_jac (E := 12) (F := 16) h.left.high h.right.high,eqn,turn,map_add,reindex_xy]
    rfl
  have hw : Bound (axis 1) (turn 26 R) 1 := reindex_y _ hr
  refine ⟨j*A,mul_ne_zero hn hA,horizontal_bound ?_,?_⟩
  · intro l hl
    have ht' := congrArg (fun W => slice W l) hh
    simp only [slice_x_mul,slice_add,slice_scale,slice_xy,ite_eq_right (by omega : 2 ≠ l),
      hw.slice_zero (by omega : (1:ℤ) < l),mul_zero,add_zero] at ht'
    exact (mul_eq_zero.mp ht').resolve_left Polynomial.X_ne_zero
  · apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := K))
    rw [← slice_x_mul,hh,slice_add,slice_scale,slice_xy,ite_eq_left rfl,hw.slice_zero (by decide)]
    ring

end J2.TwoTwentyFour.Seventh
