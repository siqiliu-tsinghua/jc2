module

public import J2.Quartic.Rows

/-! # Classification of the depressed terminal polynomial

The scale p = e/d comes from the cubic remainder. In particular no
choice of a fifth root or passage to an algebraic extension is needed.
-/

@[expose] public section
noncomputable section
namespace J2.Quartic
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {A B : Polynomial K}
  {a b c d e f g p q r J : K}

theorem Rows.nonzero (h : Rows a b c d e f g (e^2+2*d*f-a*d^2)) : d ≠ 0 := by
  intro hd
  subst d
  have he : e^3 = 0 := by linear_combination -h.next/6
  have := eq_zero_of_pow_eq_zero he
  subst e
  exact h.unit (by ring)

theorem Rows.parameters (hd : d ≠ 0)
    (h : Rows a b c d (d*p) (d*q) (d*r) ((d*p)^2+2*d*(d*q)-a*d^2)) :
    p ≠ 0 ∧ q = 27*p^2 ∧ r = -29*p^3 ∧ d = -3072*p^5 ∧
    a = 42*p^2 ∧ b = -88*p^3 ∧ c = 301*p^4 := by
  have h2 := pow_ne_zero 2 hd
  have h3 := pow_ne_zero 3 hd
  have ha : a = (3/2)*(q+p^2) := by
    apply mul_left_cancel₀ h3
    linear_combination h.low/34
  have hr : r = -p*q-2*p^3 := by
    apply mul_left_cancel₀ h3
    linear_combination h.next/6+d*h.m/6-2*p*d^3*ha
  have hb : b = 2*r+2*p*q-2*a*p := by
    apply mul_left_cancel₀ h2
    linear_combination -h.m
  have hc : c = q^2+2*p*r-a*(p^2+2*q-a)-2*b*p := by
    apply mul_left_cancel₀ h2
    linear_combination -h.n
  have he : 3*(2*q*r-b*(p^2+2*q-a)-2*c*p) = d := by
    apply mul_left_cancel₀ h2
    linear_combination h.p
  have hf : r^2-c*(p^2+2*q-a) = d*p := by
    apply mul_left_cancel₀ h2
    linear_combination h.q
  rw [hc,hb,hr,ha] at he hf
  have hd' : d = -3*p*(5*p^2+q)^2 := by linear_combination -he
  have hn := hd
  rw [hd'] at hn
  have hp := right_ne_zero_of_mul (left_ne_zero_of_mul hn)
  have hq : q = 27*p^2 := by
    apply mul_left_cancel₀ (right_ne_zero_of_mul hn)
    linear_combination -8*hf+8*p*he
  rw [hq] at ha hr hd'
  rw [hr,hq,ha] at hb
  rw [hr,hq,ha,hb] at hc
  exact ⟨hp,hq,hr.trans (by ring),hd'.trans (by ring),
    ha.trans (by ring),hb.trans (by ring),hc.trans (by ring)⟩

def canonical (p : K) :=
  X^8+C (84*p^2)*X^6+C (-176*p^3)*X^5+C (2366*p^4)*X^4+
    C (-13536*p^5)*X^3+C (26884*p^6)*X^2+C (-218864*p^7)*X+C (268777*p^8)

theorem Terminal.canonical (h : Terminal A B J) : ∃ p : K, p ≠ 0 ∧ A = Quartic.canonical p := by
  obtain ⟨a,b,c,d,e,f,g,ha⟩ := h.parts
  have hr := h.rows ha
  have hd := hr.nonzero
  obtain ⟨p,rfl⟩ := (show d ∣ e from (isUnit_iff_ne_zero.mpr hd).dvd)
  obtain ⟨q,rfl⟩ := (show d ∣ f from (isUnit_iff_ne_zero.mpr hd).dvd)
  obtain ⟨r,rfl⟩ := (show d ∣ g from (isUnit_iff_ne_zero.mpr hd).dvd)
  obtain ⟨hp,hq,hr,hd,ha',hb,hc⟩ := hr.parameters hd
  refine ⟨p,hp,?_⟩
  rw [ha,ha',hb,hc,hq,hr,hd]
  norm_num [quartic,cubic,Quartic.canonical,map_ofNat]
  ring

end J2.Quartic
