module

public import J2.FourHundred.FifteenThreeJet

/-! # A simultaneous cubic shift determined by three coefficients -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

def firstOuter (f g : K[X]) :=
  outerArc f*cofactor g (outerArc f)

def secondOuter (f g : K[X]) :=
  outerArc f*cofactor g (outerArc f)^2

theorem outer_pair (f g : K[X]) :
    ∃ p q : K[X], p.eval 0 = f.eval 0^3 ∧ q.eval 0 = f.eval 0^5 ∧
      Jet (firstOuter f g) p (3*f.eval 0^2) ∧ Jet (secondOuter f g) q (5*f.eval 0^4) := by
  obtain ⟨r,hr,h⟩ := cofactor_jet f g
  refine ⟨f*r,f*r^2,?_,?_,?_,?_⟩
  · rw [eval_mul,hr]; ring
  · rw [eval_mul,eval_pow,hr]; ring
  · unfold firstOuter
    convert (outer_jet f).mul h using 1
    rw [hr]; ring
  · unfold secondOuter
    convert (outer_jet f).mul h.square using 1
    rw [eval_pow,hr]; ring

private theorem remove_value (h : f.eval 0 ≠ 0) (g : K[X]) :
    ∃ b : K, ∃ r : K[X], g-C b*f = X*r := by
  refine ⟨g.eval 0/f.eval 0,X_dvd_iff.mpr ?_⟩
  rw [coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_C,div_mul_cancel₀ _ h,sub_self]

private theorem interpolate {p q : K[X]} (hp : p.eval 0 = a^3) (hq : q.eval 0 = a^5)
    (ha : a ≠ 0) : ∃ b c : K, ∃ t : K[X],
      q-C (a^4)⁻¹*p^3-X*(C b*p^2)-X^2*(C c*p) = X^3*t := by
  have hd : p.eval 0 ≠ 0 := hp.trans_ne (pow_ne_zero _ ha)
  have he : X ∣ q-C (a^4)⁻¹*p^3 := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,hq,eval_mul,eval_C,eval_pow,hp]
    field_simp
    ring
  obtain ⟨u,hu⟩ := he
  obtain ⟨b,v,hv⟩ := remove_value (f:=p^2) (by rw [eval_pow]; exact pow_ne_zero _ hd) u
  obtain ⟨c,t,ht⟩ := remove_value hd v
  refine ⟨b,c,t,?_⟩
  rw [hu,← mul_sub,hv,← mul_assoc,← sq,← mul_sub,ht]
  ring

structure OuterShift (U V W : Plane K) (a b c : K) : Prop where
  nz : a ≠ 0
  input : ∃ u : K, u ≠ 0 ∧ border U = C u
  output : ∃ v : K, v ≠ 0 ∧ border W = C v*X
  relation : V-MvPolynomial.C a*U^3-x K^5*(MvPolynomial.C b*U^2)-
    x K^10*(MvPolynomial.C c*U) = x K^11*W

theorem outer_shift [CharZero K] (hf : f.eval 0 ≠ 0) (g : K[X]) :
    ∃ a b c : K, ∃ W, OuterShift (firstOuter f g) (secondOuter f g) W a b c := by
  obtain ⟨p,q,hp,hq,h,k⟩ := outer_pair f g
  obtain ⟨b,c,t,ht⟩ := interpolate hp hq hf
  have he := ((k.sub ((Jet.constant (f.eval 0^4)⁻¹).mul h.cube)).sub
    (((Jet.constant b).mul h.square).shift (n:=1) (by decide))).sub
    (((Jet.constant c).mul h).shift (n:=2) (by decide))
  simp only [eval_C,hp,zero_mul,add_zero,sub_zero,pow_one,ht] at he
  obtain ⟨W,hw,hd⟩ := he
  refine ⟨_,b,c,x K^4*slow t+W,inv_ne_zero (pow_ne_zero 4 hf),?_,?_,?_⟩
  · exact ⟨_,pow_ne_zero 3 hf,by rw [h.at_zero,hp]⟩
  · refine ⟨-4*f.eval 0^4,by exact mul_ne_zero (by norm_num) (pow_ne_zero _ hf),?_⟩
    rw [map_add,map_mul,map_pow,border_x,zero_pow (by decide : 4 ≠ 0),zero_mul,zero_add,hd]
    congr 2
    field_simp
    ring
  · rw [map_mul,map_pow,slow_X] at hw
    refine hw.trans ?_
    ring

end J2.FourHundred.FifteenThree
