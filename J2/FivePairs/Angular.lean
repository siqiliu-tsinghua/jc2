module

public import J2.TwoHundred.Angle

/-! # A scale-free terminal invariant at the fourfold centre -/

@[expose] public section
noncomputable section
namespace J2.FivePairs
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {a b c d e f u v w z t p q l m r : K}

def Quartic (r : K) : Prop := 231660*r^4-23220*r^3+47115*r^2-2832*r+64 = 0

/-- Use the nonzero scale f/e of the terminal (3,4) form. -/
structure AngleData (p e d t : K) : Prop where
  en : e ≠ 0
  last : d*t ≠ 0
  fifth : t = 4*d*p/3+4*e^2/9
  sixth : 18*d-2*e^2-18*e*p+9*e = 0
  seventh : 3*d*p+3*d-e^2-3*e*p^2 = 0
  eighth : 12*d^2+2*d*e^2+3*d*e*p^2+3*d*e*p-3*e^3*p-3*e^3-3*e^2*p^3 = 0

theorem angular_scale (he : e ≠ 0)
    (h : TwoHundred.Scalars (3*p) (3*p^2+e) (p^3+p*e+e) d (4*p)
      (4*e/3+6*p^2) (8*e*p/3+4*e/3+4*p^3) z t) :
    AngleData p e d t := by
  have hz : z = 4*d/3+2*e^2/9+4*e*p^2/3+4*e*p/3+p^4 := by linear_combination -h.fourth/12
  subst z
  have ht : t = 4*d*p/3+4*e^2/9 := by linear_combination -h.fifth/15
  refine ⟨he,h.last,ht,?_,?_,?_⟩
  · apply mul_left_cancel₀ he
    subst t
    linear_combination 9/4*h.sixth
  · apply mul_left_cancel₀ he
    subst t
    linear_combination 9/4*h.seventh
  subst t
  linear_combination 9/4*h.eighth

theorem normalize_full (h : TwoHundred.Scalars a b c d u v w z t) :
    ∃ p e d' t' l : K, AngleData p e d' t' ∧ l ≠ 0 ∧ d*t = l^9*(d'*t') ∧
      a = 3*l*p ∧ b = l^2*(3*p^2+e) ∧ c = l^3*(p^3+p*e+e) := by
  obtain ⟨p,e,f,he,hf,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h.read
  obtain ⟨l,hl,rfl⟩ : ∃ l, l ≠ 0 ∧ f = l*e :=
    ⟨f/e,div_ne_zero hf he,(div_mul_cancel₀ f he).symm⟩
  obtain ⟨p,rfl⟩ : ∃ p', p = l*p' := ⟨p/l,(mul_div_cancel₀ _ hl).symm⟩
  obtain ⟨e,rfl⟩ : ∃ e', e = l^2*e' := ⟨e/l^2,(mul_div_cancel₀ _ (pow_ne_zero _ hl)).symm⟩
  obtain ⟨d,rfl⟩ : ∃ d', d = l^4*d' := ⟨d/l^4,(mul_div_cancel₀ _ (pow_ne_zero _ hl)).symm⟩
  obtain ⟨z,rfl⟩ : ∃ z', z = l^4*z' := ⟨z/l^4,(mul_div_cancel₀ _ (pow_ne_zero _ hl)).symm⟩
  obtain ⟨t,rfl⟩ : ∃ t', t = l^5*t' := ⟨t/l^5,(mul_div_cancel₀ _ (pow_ne_zero _ hl)).symm⟩
  refine ⟨p,e,d,t,l,angular_scale (z := z) (right_ne_zero_of_mul he) ?_,hl,by ring,by ring,by ring,by ring⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,fun hh => h.last (by rw [mul_mul_mul_comm,hh,mul_zero])⟩
  · ring
  · ring
  · ring
  · apply mul_left_cancel₀ (pow_ne_zero 4 hl); linear_combination h.fourth
  · apply mul_left_cancel₀ (pow_ne_zero 5 hl); linear_combination h.fifth
  · apply mul_left_cancel₀ (pow_ne_zero 6 hl); linear_combination h.sixth
  · apply mul_left_cancel₀ (pow_ne_zero 7 hl); linear_combination h.seventh
  apply mul_left_cancel₀ (pow_ne_zero 8 hl)
  linear_combination h.eighth

theorem normalize (h : TwoHundred.Scalars a b c d u v w z t) :
    ∃ p e d' t' l : K, AngleData p e d' t' ∧ l ≠ 0 ∧ d*t = l^9*(d'*t') ∧
      c-2*(a/3)*(b-3*(a/3)^2)-(a/3)^3 = l^3*(e*(1-p)) := by
  obtain ⟨p,e,d',t',l,hp,hl,hd,ha,hb,hc⟩ := normalize_full h
  refine ⟨p,e,d',t',l,hp,hl,hd,?_⟩
  rw [ha,hb,hc]
  ring

def quad (p : K) := 2*p^2-6*p+3
def cubic (p : K) := 2*p^3-6*p^2+3
def base (p : K) := 8*p^4-48*p^3+111*p^2-114*p+45
def value (p : K) := (-128*p^3-228*p^2+1008*p-700)/2145

theorem AngleData.project (h : AngleData p e d t) :
    base p = 0 ∧ quad p * cubic p ≠ 0 ∧
      4*(e*(1-p))^3/(9*(d*t)) = 6*(p-2)*(p-1)^4/(quad p * cubic p) := by
  have hh : 2*(2-p)*e = 9*(p-1) := by
    apply mul_left_cancel₀ h.en
    linear_combination (p+1)*h.sixth-6*h.seventh
  have hn : 2-p ≠ 0 := by
    intro he
    have hp : p = 2 := by linear_combination -he
    rw [hp] at hh
    norm_num at hh
  have hm : p-1 ≠ 0 := by
    intro hc
    exact mul_ne_zero (mul_ne_zero (by norm_num : (2:K) ≠ 0) hn) h.en (by rw [hh,hc,mul_zero])
  have he : e = 9*(p-1)/(2*(2-p)) := (eq_div_iff (by simpa using hn)).mpr (by rw [mul_comm,hh])
  have hd : d = -9*(p-1)*quad p/(4*(2-p)^2) := by
    have hx : d = (2*e^2+18*e*p-9*e)/18 := by linear_combination h.sixth/18
    rw [hx,he,quad]
    field_simp
    ring
  have ht : t = -3*(p-1)*cubic p/(2-p)^2 := by
    rw [h.fifth,hd,he,quad,cubic]
    field_simp
    ring
  have hc : quad p * cubic p ≠ 0 := by
    intro hz
    apply h.last
    rw [hd,ht]
    field_simp
    linear_combination 27*(p-1)^2*hz
  refine ⟨?_,hc,?_⟩
  · have hb : 12*d^2+2*d*e^2+3*d*e*p^2+3*d*e*p-3*e^3*p-3*e^3-3*e^2*p^3 =
        243*(p-1)^2*base p/(8*(2-p)^4) := by
      rw [hd,he,quad,base]
      field_simp
      ring
    rw [h.eighth,eq_comm,div_eq_zero_iff] at hb
    exact (mul_eq_zero.mp (hb.resolve_right (by simp [hn]))).resolve_left (by simp [hm])
  rw [hd,ht,he]
  have hq := left_ne_zero_of_mul hc
  have hl := right_ne_zero_of_mul hc
  field_simp
  ring

theorem value_eq (h : base p = 0) (hn : quad p*cubic p ≠ 0) :
    6*(p-2)*(p-1)^4/(quad p*cubic p) = value p := by
  rw [div_eq_iff hn,quad,cubic,value]
  unfold base at h
  linear_combination (64*p^4+114*p^3-720*p^2+998*p-432)/2145*h

theorem quartic_value (h : base p = 0) : Quartic (value p) := by
  unfold Quartic value
  unfold base at h
  linear_combination 16*(8388608*p^8 + 110100480*p^7 + 439664640*p^6 + 205071360*p^5 -
    1601692920*p^4 + 29484144*p^3 + 3068247375*p^2 - 5323785750*p + 4792601925)/365525875*h

theorem quartic (h : TwoHundred.Scalars a b c d u v w z t) :
    Quartic (4*(c-2*(a/3)*(b-3*(a/3)^2)-(a/3)^3)^3/(9*(d*t))) := by
  obtain ⟨p,e,d',t',l,hp,hl,hd,he⟩ := normalize h
  obtain ⟨hb,hn,ht⟩ := hp.project
  rw [hd,he,mul_pow,← pow_mul,show 3*3 = (9:ℕ) by decide,mul_left_comm 4,mul_left_comm 9,
    mul_div_mul_left _ _ (pow_ne_zero 9 hl),ht,value_eq hb hn]
  exact quartic_value hb

end J2.FivePairs
