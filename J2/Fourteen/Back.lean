module

public import J2.Fourteen.Read
public import J2.ElevenFive.Reverse

/-! # Reversing the fourteenfold equation and the second variation -/

@[expose] public section
noncomputable section
namespace J2.Fourteen
open Polynomial GD

variable {K : Type*} [Field K] {A B p q S T U V N W Z f g L : K[X]}
    {κ J u v a b c d μ : K} {i j k m n : ℕ}

open ElevenFive in
theorem Terminal.reverse (h : Terminal A B κ) :
    Fourteen.Angle (C A.leadingCoeff⁻¹*reflect 12 A) (C B.leadingCoeff⁻¹*reflect 15 B)
      (-(A.leadingCoeff⁻¹*B.leadingCoeff⁻¹*κ)) := by
  obtain ⟨ha,hf⟩ := rev_normal h.da (by decide)
  obtain ⟨hb,hg⟩ := rev_normal h.db (by decide)
  let a := A.leadingCoeff⁻¹
  let b := B.leadingCoeff⁻¹
  have hc := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha hb) h.ne)
  have hw : theta 5 4 (C a*A) (C b*B) = C (a*b*κ)*X^2 := by
    rw [theta_eq,derivative_C_mul,derivative_C_mul,map_mul,map_mul]
    push_cast
    linear_combination X*C a*C b*h.eqn
  have hh := reflect_theta (i := 12) (j := 15) ((natDegree_C_mul_le a A).trans h.da.le)
    ((natDegree_C_mul_le b B).trans h.db.le) (by decide : 5*12 = 4*15)
  rw [hw,reflect_C_mul,reflect_monomial,revAt_le (by decide),reflect_C_mul,reflect_C_mul] at hh
  refine ⟨hf,hg,scalar_le _ (rev_degree h.da.le (j := 1) (by simpa using h.za)),
    scalar_le _ (rev_degree h.db.le (j := 1) (by simpa using h.zb)),hc,?_⟩
  rw [map_neg,neg_mul]
  exact neg_eq_iff_eq_neg.mp hh.symm

def grad (f : K[X]) := X*(12*f-GD.radial f)

def back (v : K) (m : ℕ) (f : K[X]) := C v*(4*(12*f-GD.radial f)-m*f)

def checkRows (f p Z : K[X]) (v c d : K) :=
  4*f*(Z+back v 3 p+2*C c*grad p+2*C d*grad f+C c^2*grad (grad f))-
    3*(p+C c*grad f)^2

theorem rev_grad (hd : A.natDegree ≤ 12) :
    reflect 12 (derivative A) = grad (reflect 12 A) := by
  have hl : (derivative A).natDegree ≤ 11 := (natDegree_derivative_le _).trans (by omega)
  rw [ElevenFive.rev_raise hl 1,pow_one,ElevenFive.rev_slope hd]
  rfl

theorem rev_move (hd : A.natDegree ≤ 12) :
    reflect 12 (move v m A) = back v m (reflect 12 A) := by
  rw [move,← map_ofNat C (n := 4),← map_natCast C (n := m),reflect_C_mul,reflect_sub,
    reflect_C_mul,reflect_C_mul,reflect_radial hd,map_ofNat,map_natCast]
  norm_num [back]

open ElevenFive in
theorem rev_test (h : Fourteen.Terminal A B κ) (l : Layer A p Z W v) (c d : K) :
    reflect 24 (test A p Z v c d) =
      checkRows (reflect 12 A) (reflect 12 p) (reflect 12 Z) v c d := by
  have hf : (derivative A).natDegree ≤ 12 := (natDegree_derivative_le _).trans (by rw [h.da]; decide)
  have hp : (derivative p).natDegree ≤ 12 := (natDegree_derivative_le _).trans
    ((Nat.sub_le ..).trans l.dp)
  have hu := sum_le l.dp (scalar_le c hf)
  have ht := sum_le (sum_le (sum_le (sum_le l.dz (move_bound l.dp v 3)) (scalar_le (2*c) hp))
    (scalar_le (2*d) hf)) (scalar_le (c^2) ((natDegree_derivative_le _).trans ((Nat.sub_le ..).trans hf)))
  rw [test,← map_ofNat C (n := 4),← map_ofNat C (n := 3),
    show 2*C c = C (2*c) by simp [map_ofNat],show 2*C d = C (2*d) by simp [map_ofNat],
    ← map_pow,mul_assoc (C 4),sq (p+_),reflect_sub,reflect_C_mul,reflect_C_mul,reflect_mul _ _ h.da.le ht,
    reflect_mul _ _ hu hu]
  simp only [reflect_add,reflect_C_mul,rev_move l.dp,rev_grad h.da.le,
    rev_grad l.dp,rev_grad hf]
  simp only [map_ofNat,map_mul,checkRows,sq,mul_assoc]

theorem rows_scale (a : K) :
    checkRows (C a*f) (C a*p) (C a*Z) v c d = C a^2*checkRows f p Z v c d := by
  have hg (p : K[X]) : grad (C a*p) = C a*grad p := by
    rw [grad,grad,GD.radial,derivative_C_mul,GD.radial]
    ring
  have hb : back v 3 (C a*p) = C a*back v 3 p := by
    rw [back,back,GD.radial,derivative_C_mul,GD.radial]
    ring
  rw [checkRows,hb,hg,hg,hg,checkRows]
  ring

structure Packet (f W Z : K[X]) (v c d : K) : Prop where
  unit : v ≠ 0
  dw : W.natDegree ≤ 19
  source : -theta 7 4 f W = 7*(X^19*Z)
  low : X^6 ∣ checkRows f (back v 4 f) Z v c d

theorem Layer.reverse (h : Terminal A B κ) (l : Layer A p Z W v)
    (hw : (test A p Z v c d).natDegree ≤ 18) (a : K) :
    Packet (C a*reflect 12 A) (reflect 21 W) (C a*reflect 12 Z) v c d := by
  refine ⟨l.active,ElevenFive.rev_degree l.dw l.low,?_,?_⟩
  · have hm : -theta 7 4 (reflect 12 A) (reflect 21 W) = 7*(X^19*reflect 12 Z) := by
      rw [← reflect_theta h.da.le l.dw (by decide : 7*12 = 4*21),l.second,← map_ofNat C (n := 7),
        reflect_C_mul,ElevenFive.rev_monomial l.dz (by decide : 2 ≤ 21)]
    rw [theta_eq] at hm
    rw [theta_eq,derivative_C_mul]
    linear_combination C a*hm
  have hz : X^6 ∣ reflect 24 (test A p Z v c d) := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    rw [coeff_reflect,revAt_le (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [rev_test h l] at hz
  have hb : back v 4 (C a*reflect 12 A) = C a*reflect 12 p := by
    rw [l.first,rev_move h.da.le,back,back,GD.radial,derivative_C_mul,GD.radial]
    ring
  rw [hb,rows_scale]
  exact dvd_mul_of_dvd_right hz _

theorem Regular.packet [CharZero K] [IsAlgClosed K] {P Q : Plane K} (h : Regular P Q f J) :
    ∃ F G W Z : K[X], ∃ v c d κ, Angle F G κ ∧ Packet F W Z v c d := by
  obtain ⟨A,B,p,Z,W,v,c,d,ht,hl,hw⟩ := h.extract
  exact ⟨_,_,_,_,_,_,_,_,ht.reverse,hl.reverse ht hw _⟩

end J2.Fourteen
