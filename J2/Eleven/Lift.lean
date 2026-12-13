module

public import J2.GD.Jet.Theta
public import J2.Good.Orders

/-! # The elevenfold corner at the prime 19

The highest coefficients need not survive reduction. Keep an auxiliary
polynomial L with κ X^19 L = 19 (f^4-g^3) and L(0)=1, and carry the next
coefficient identity in characteristic zero before passing to the residue field.
-/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Eleven
open Good

variable {K : Type*} [Field K] {f g l : Polynomial K}

structure Corner (f g : Polynomial K) : Prop where
  f0 : f.coeff 0 = 1
  g0 : g.coeff 0 = 1
  df : f.natDegree = 8
  dg : g.natDegree = 11
  bracket : ∃ c : K, c ≠ 0 ∧ 4*derivative f*g-3*f*derivative g = C c * X^18

variable [CharZero K]

theorem Corner.jet (h : Corner f g) : GD.Jet 4 3 19 f g := by
  apply (GD.jet_iff (by decide : 0 < 3) (by rw [← coeff_zero_eq_eval_zero,h.f0])
    (by rw [← coeff_zero_eq_eval_zero,h.g0])).mpr
  obtain ⟨c,_,he⟩ := h.bracket
  refine ⟨C c,?_⟩
  unfold GD.theta GD.radial
  push_cast
  linear_combination X*he

theorem Corner.auxiliary (h : Corner f g) :
    ∃ l : Polynomial K, l.coeff 0 = 1 ∧ l.natDegree ≤ 14 ∧
      19*(f^4-g^3) = X*(4*derivative f*g-3*f*derivative g)*l ∧
      g*(19*l+X*derivative l)-3*X*derivative g*l = 19*f^3 := by
  obtain ⟨c,hc,he⟩ := h.bracket
  let b := C ((19:K)/c)*(f^4-g^3)
  have hb : C c*b = 19*(f^4-g^3) := by
    unfold b
    rw [← mul_assoc,← map_mul,mul_div_cancel₀ _ hc,map_ofNat]
  have hd : X^19 ∣ b := dvd_mul_of_dvd_right (by
    simpa only [neg_sub] using dvd_neg.mpr h.jet.agree) _
  obtain ⟨l,hl⟩ := hd
  rw [hl,← mul_assoc] at hb
  have hd' := congrArg derivative hb
  simp only [derivative_mul,derivative_C,derivative_pow,derivative_X,derivative_sub,
    derivative_ofNat,zero_mul,zero_add,mul_one] at hd'
  norm_num [map_ofNat] at hd'
  have he' : g*(19*l+X*derivative l)-3*X*derivative g*l = 19*f^3 := by
    apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero 18 X_ne_zero))
    linear_combination g*hd' - 3*derivative g*hb + 19*f^3*he
  have h0 := congrArg (fun p => eval 0 p) he'
  simp only [eval_sub,eval_add,eval_mul,eval_ofNat,eval_X,zero_mul,add_zero,
    eval_pow,← coeff_zero_eq_eval_zero,h.f0,h.g0,one_pow,one_mul,mul_one] at h0
  have hl0 : l.coeff 0 = 1 := by linear_combination h0/19
  have hdeg : b.natDegree ≤ 33 := by
    refine (natDegree_C_mul_le ..).trans (natDegree_sub_le .. |>.trans ?_)
    rw [natDegree_pow,natDegree_pow,h.df,h.dg]
    decide
  rw [hl,natDegree_X_pow_mul _ (Good.ne_zero hl0)] at hdeg
  refine ⟨l,hl0,by omega,?_,he'⟩
  rw [he,← hb]
  ring

/-- The degree 19 equation after dividing out 19 in characteristic zero. -/
def Next {R : Type*} [CommRing R] (f g l : Polynomial R) : Prop :=
  2*(l*g^16).coeff 19 = (g^15*f^3).coeff 19 + (derivative g*l*g^15).coeff 18

theorem next_coefficient
    (he : g*(19*l+X*derivative l)-3*X*derivative g*l = 19*f^3) : Next f g l := by
  have hd : 19*(l*g^16) + X*derivative (l*g^16) =
      19*(g^15*f^3 + X*(derivative g*l*g^15)) := by
    rw [derivative_mul,derivative_pow]
    norm_num [map_ofNat]
    linear_combination g^15*he
  have hh := congrArg (fun p => coeff p 19) hd
  simp only [coeff_add,coeff_ofNat_mul,coeff_X_mul,coeff_derivative] at hh
  norm_num at hh
  unfold Next
  linear_combination hh/19

structure Model {R : Type*} [CommRing R] (f g l : Polynomial R) : Prop where
  f0 : f.coeff 0 = 1
  g0 : g.coeff 0 = 1
  l0 : l.coeff 0 = 1
  df : f.natDegree ≤ 8
  dg : g.natDegree ≤ 11
  dl : l.natDegree ≤ 14
  first : 19*(f^4-g^3) = X*(4*derivative f*g-3*f*derivative g)*l
  second : g*(19*l+X*derivative l)-3*X*derivative g*l = 19*f^3
  third : Next f g l

omit [CharZero K] in
theorem dilate_degree (p : Polynomial K) (d : K) :
    (dilate d p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_dilate,coeff_eq_zero_of_natDegree_lt hn,zero_mul]

theorem Corner.model (h : Corner f g) :
    ∃ l : Polynomial K, ∀ d : K, Model (dilate d f) (dilate d g) (dilate d l) := by
  obtain ⟨l,hl,hl',ha,hb⟩ := h.auxiliary
  refine ⟨l,fun d => ?_⟩
  have ha' := congrArg (dilate d) ha
  have hb' := congrArg (dilate d) hb
  simp only [map_mul,map_add,map_sub,map_pow,map_ofNat,dilate_X] at ha' hb'
  have he : dilate d g*(19*dilate d l+X*derivative (dilate d l))-
      3*X*derivative (dilate d g)*dilate d l = 19*dilate d f^3 := by
    rw [derivative_dilate,derivative_dilate]
    linear_combination hb'
  refine ⟨by simp [coeff_dilate,h.f0],by simp [coeff_dilate,h.g0],by simp [coeff_dilate,hl],
    (dilate_degree ..).trans h.df.le,(dilate_degree ..).trans h.dg.le,
    (dilate_degree ..).trans hl',?_,he,next_coefficient he⟩
  rw [derivative_dilate,derivative_dilate]
  linear_combination ha'

end J2.Eleven
