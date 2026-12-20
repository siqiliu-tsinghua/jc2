module

public import J2.FourHundred.FifteenThreeSharp
public import J2.Residue.SingleSeries
public import J2.Transfer.Return

/-! # The pole of order three forces a common shift at infinity -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

namespace Setup

omit [CharZero K] in
theorem denominator (s : Setup P Q U V f J) (n : ℕ) :
    (slice P 60)^n * slice P 60 ∣ X^(180*(n+1)) := by
  rw [← pow_succ, pow_mul]
  apply pow_dvd_pow_of_dvd
  apply GD.dvd_of_orders s.firstNe
  intro t
  by_cases ht : t = 0
  · rw [ht,s.firstOrd,order_pow X_ne_zero,simple_order (f:=(X:K[X])) (by simp) (by simp),
      mul_one]
  have hl := Cover.two_orders s.firstNe ht
  rw [s.firstOrd,s.firstDeg] at hl
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem column (s : Setup P Q U V f J) {A : K[X]} (h : Fraction P Q 60 A R) :
    ∃ W, AtIndex U V 60 512 41 ((slice W 59).coeff 41) ∧
      Expansion (slice R 59) (A*slice P 60) (slice W 59) 44 512 := by
  have hu : (slice U 60).eval 0 = 1 := by
    rw [slice_border,s.first,←show (f^3).natDegree = 60 by rw [natDegree_pow,s.degree],
      coeff_natDegree]
    exact (s.monic.pow 3).leadingCoeff
  have h₁ : scaleY (X^4) (subst (x K) (moveY (C 0)) U) =
      x K^60*(MvPolynomial.C 1*P) := by
    simpa [moveY,s.leftU] using (Bound.undo_column (u:=4) (E:=60) s.leftB)
  have h₂ : scaleY (X^4) (subst (x K) (moveY (C 0)) V) =
      x K^100*(MvPolynomial.C 1*Q) := by
    simpa [moveY,s.rightV] using (Bound.undo_column (u:=4) (E:=100) s.rightB)
  have h₃ : Bound (axis 1) U ↑(60:ℕ) := by rw [s.leftU]; exact reindex_y _ s.firstTop.bound
  obtain ⟨B,W,hw,_,he⟩ := h.column s.firstTop (by decide) h₃ h₁ h₂ one_ne_zero
    one_ne_zero (e:=44) rfl hu (N:=512) (by decide)
  exact ⟨W,⟨B,W,hw,(slice_coeff ..).symm⟩,he⟩

theorem regular (s : Setup P Q U V f J) (h : ¬AtIndex U V 60 512 41 0) :
    RegularAt (atInfinity 240 P) 60 4 := by
  obtain ⟨n,R,hr⟩ := fraction s.firstTop.bound (by decide) s.height
  obtain ⟨W,hw,he⟩ := s.column hr
  have hw' : (slice W 59).coeff 41 ≠ 0 := fun e => h (e ▸ hw)
  have ha := pow_ne_zero n s.firstNe
  have hd := mul_ne_zero ha s.firstNe
  obtain ⟨T,c,hc,ht,hW⟩ := he.polynomial hd (dvd_mul_of_dvd_right (s.denominator n) (slice R 59))
  have hn : T.coeff 41 ≠ 0 := by
    have hl := X_pow_dvd_iff.mp hW 41 (by decide)
    rw [coeff_sub,coeff_C_mul,sub_eq_zero] at hl
    exact hl.trans_ne (mul_ne_zero hc hw')
  have hT : T ≠ 0 := fun e => hn (by rw [e,coeff_zero])
  have hR : slice R 59 ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at ht
    exact mul_ne_zero hd hT ht.symm
  have hu := congrArg natDegree ht
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hR,natDegree_X_pow,natDegree_mul hd hT] at hu
  have hlow := le_natDegree_of_ne_zero hn
  have hhigh := hr.infinity s.firstTop.bound (by decide) ha s.firstNe hR s.kell (b:=1)
    (by rw [s.firstDeg]; exact s.firstTotal) (by decide : 0 < 3) (by rw [s.firstDeg])
  exact hr.infinity_common s.firstTop.bound (by decide) ha s.firstNe hR s.kell s.firstTotal
    (by rw [s.firstDeg]) (l:=3) (by decide) rfl (by norm_num at hhigh ⊢; omega)

end Setup


end J2.FourHundred.FifteenThree
