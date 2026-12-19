module

public import J2.Thirteen.Binomial

/-! # Two low-degree identities from the twenty-fifth order jet -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eighteen
open Polynomial GD Residue

variable {K : Type*} [Field K] [CharZero K]
    {A B T W R f g l : K[X]} {u J : K}

/-- The first three terms of the expansion, scaled by eight. -/
def approx (T B : Polynomial K) :=
  8*T^5+20*X^5*B*T^3+15*X^10*B^2*T

omit [CharZero K] in
theorem truncation (T B : Polynomial K) :
    X^20 ∣ (approx T B)^2-64*(T^2+X^5*B)^5+40*X^15*B^3*T^4 := by
  refine ⟨-95*B^4*T^2-64*X^5*B^5,?_⟩
  unfold approx
  ring

theorem truncated (h : GD.Jet 5 2 20 (T^2+X^5*B) g)
    (h0 : T.eval 0 = 1) (dT : T.natDegree ≤ 3) (dB : B.natDegree = 2)
    (dg : g.natDegree ≤ 18) : ∃ W : K[X], W.natDegree ≤ 3 ∧ 8*g = approx T B+X^15*W := by
  have hd : X^15 ∣ (8*g+approx T B)*(8*g-approx T B) := by
    obtain ⟨P,hP⟩ := h.agree
    obtain ⟨Q,hQ⟩ := truncation T B
    refine ⟨X^5*(64*P-Q)+40*B^3*T^4,?_⟩
    linear_combination 64*hP-hQ
  have hz : (8*g+approx T B).eval 0 ≠ 0 := by
    norm_num [approx,h.value,h0]
  obtain ⟨w,hw⟩ := (GD.xpow_cancel hz).mp hd
  have dw : w.natDegree ≤ 3 := by
    have hv : (X^15*w).natDegree ≤ 18 := by
      rw [← hw]
      unfold approx
      compute_degree
      omega
    by_cases hw : w = 0
    · rw [hw,natDegree_zero]; decide
    rw [mul_comm,natDegree_mul hw (by simp),natDegree_X_pow] at hv
    omega
  exact ⟨w,dw,by linear_combination hw⟩


theorem fit (h : Jet 5 2 25 (T^2+X^5*B) g) (h₀ : T.eval 0 = 1)
    (dt : T.natDegree ≤ 3) (db : B.natDegree = 2) (dg : g.natDegree ≤ 18) :
    ∃ R L : K[X], R.natDegree ≤ 3 ∧ L.natDegree ≤ 1 ∧
      B^3-T*R = X^5*L ∧ X^5 ∣ 8*T^2*L-B^4 := by
  obtain ⟨W,dw,hw⟩ := truncated (h.lower (by decide)) h₀ dt db dg
  have hd : X^10 ∣ T^4*(16*W*T-40*B^3)+X^5*(40*W*B*T^3-95*B^4*T^2) := by
    rw [← mul_dvd_mul_iff_left (show (X:K[X])^15 ≠ 0 by simp),← pow_add]
    obtain ⟨P,hP⟩ := h.agree
    refine ⟨64*P+(64*B^5-30*W*B^2*T)-X^5*W^2,?_⟩
    have he : (8*g)^2 = (approx T B+X^15*W)^2 := by rw [hw]
    unfold approx at he
    linear_combination 64*hP-he
  let R := C ((2:K)/5)*W
  have dR : R.natDegree ≤ 3 := by unfold R; compute_degree; omega
  have hR : 5*R = 2*W := by
    unfold R
    rw [← mul_assoc,← map_ofNat C 5,← map_mul]
    norm_num [map_ofNat]
  have ht : X^5 ∣ B^3-T*R := by
    rw [← xpow_cancel (show ((-40:K[X])*T^4).eval 0 ≠ 0 by norm_num [h₀])]
    obtain ⟨V,hV⟩ := hd
    exact ⟨X^5*V-(40*W*B*T^3-95*B^4*T^2),by linear_combination hV + 8*T^5*hR⟩
  obtain ⟨L,hL⟩ := ht
  have dL : L.natDegree ≤ 1 := by
    by_cases hh : L = 0
    · simp [hh]
    have hh' : (X^5*L).natDegree ≤ 6 := by
      rw [← hL]
      compute_degree; omega
    rw [natDegree_mul (by simp) hh,natDegree_X_pow] at hh'
    omega
  refine ⟨R,L,dR,dL,hL,?_⟩
  rw [← xpow_cancel (show ((-5:K[X])*T^2).eval 0 ≠ 0 by norm_num [h₀]),
    ← mul_dvd_mul_iff_left (show (X:K[X])^5 ≠ 0 by simp)]
  obtain ⟨V,hV⟩ := hd
  refine ⟨V+100*B*T^2*L,?_⟩
  linear_combination hV + (8*T^5+20*X^5*B*T^3)*hR + (40*T^4+100*X^5*B*T^2)*hL

set_option maxHeartbeats 1600000 in
theorem incompatible {e u v p q r w x y z m n : K}
    (hv : v ≠ 0)
    (h0 : w = e^3)
    (h1 : x+p*w = 3*e^2*u)
    (h2 : y+p*x+q*w = 3*e^2*v+3*e*u^2)
    (h3 : z+p*y+q*x+r*w = 6*e*u*v+u^3)
    (h4 : p*z+q*y+r*x = 3*e*v^2+3*u^2*v)
    (h5 : q*z+r*y+m = 3*u*v^2)
    (h6 : r*z+n = v^3)
    (g0 : 8*m = e^4)
    (g1 : 8*(n+2*p*m) = 4*e^3*u)
    (g2 : 8*(2*p*n+(p^2+2*q)*m) = 4*e^3*v+6*e^2*u^2)
    (g3 : 8*((p^2+2*q)*n+(2*r+2*p*q)*m) = 12*e^2*u*v+4*e*u^3)
    (g4 : 8*((2*r+2*p*q)*n+(2*p*r+q^2)*m) = 6*e^2*v^2+12*e*u^2*v+u^4) : False := by
  subst w
  have hm : m = e^4/8 := by linear_combination g0/8
  subst m
  by_cases he : e = 0
  · subst e
    norm_num at h1 g1
    subst x n
    norm_num at h2 g4
    have hu : u = 0 := by by_contra hn; exact pow_ne_zero 4 hn g4.symm
    subst y u
    norm_num at h3
    subst z
    norm_num at h6
    exact pow_ne_zero 3 hv h6.symm
  obtain ⟨a,rfl⟩ : ∃ a, u = e*a := ⟨u/e,by field_simp⟩
  obtain ⟨b,rfl⟩ : ∃ b, v = e*b := ⟨v/e,by field_simp⟩
  obtain ⟨d,rfl⟩ : ∃ d, n = e^4*d/8 := ⟨8*n/e^4,by field_simp⟩
  have hp : p = 2*a-d/2 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 he)
    linear_combination g1/2
  subst p
  have hq : q = a^2+2*b-a*d+3*d^2/8 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 he)
    linear_combination g2/2
  subst q
  have hr : r = 2*a*b-(a^2+2*b)*d/2+3*a*d^2/4-5*d^3/16 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 he)
    linear_combination g3/2
  subst r
  have hx : x = e^3*(a+d/2) := by linear_combination h1
  subst x
  have hy : y = e^3*(b+a*d/2-d^2/8) := by linear_combination h2
  subst y
  have hz : z = e^3*(b*d/2-a*d^2/8+d^3/16) := by linear_combination h3
  subst z
  have hk : d^2*(16*b-8*a*d+5*d^2) = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 he)
    linear_combination 128*e*h4 - 64*g4
  rcases mul_eq_zero.mp hk with hd|hb
  · have hd' : d = 0 := by by_contra hn; exact pow_ne_zero 2 hn hd
    subst d
    apply pow_ne_zero 2 hv
    apply mul_left_cancel₀ he
    linear_combination -h4
  have hb' : b = a*d/2-5*d^2/16 := by linear_combination hb/16
  subst b
  by_cases hd : d = 0
  · simp [hd] at hv
  have hf : 32*a^2-64*a*d+35*d^2 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 he) (pow_ne_zero 2 hd))
    linear_combination -256*h4
  have hl : 48*a-41*d = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 he) (pow_ne_zero 5 hd))
    linear_combination 4096*h6-4096*d*h5-2*e^3*d^3*(4*a+d)*hf
  apply pow_ne_zero 2 hd
  linear_combination (48^2*hf-(1536*a-1760*d)*hl)/8480

end J2.ThreeEightyNine.Eighteen
