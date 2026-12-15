module

public import J2.Poles.TriplePair

/-! # The quadratic invariant of the first and third powers at a triple centre -/

@[expose] public section
noncomputable section
namespace J2.TripleTrace
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] {J u v w b a c : K}
    {A B R S : Polynomial K}

/-- In terms of I = -w/(J*v²) the equation reads 60 I² - 84 I + 23 = 0. -/
def Law (J v w : K) : Prop :=
  v ≠ 0 ∧ 60*w^2+84*J*v^2*w+23*J^2*v^4 = 0

theorem Law.incompatible (h : Law J v w) (g : Law J a b)
    (hj : J ≠ 0) (hv : v+a = 0) (hw : w+b = 0) : False := by
  obtain ⟨hv₀,he⟩ := h
  rw [eq_neg_of_add_eq_zero_right hv,eq_neg_of_add_eq_zero_right hw] at g
  have hz : w = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero hj (pow_ne_zero 2 hv₀))
    linear_combination (he-g.2)/168
  rw [hz] at he
  exact mul_ne_zero (pow_ne_zero 2 hj) (pow_ne_zero 4 hv₀) (by linear_combination he/23)

theorem Law.twice (h : Law (2*J) v w) : Law J (2*v) (2*w) :=
  ⟨mul_ne_zero (by norm_num) h.1,by linear_combination 4*h.2⟩

def top (u v b : K) := v^3*(20*b^2-54*b*u*v^2+39*u^2*v^4)/9

theorem law (hv : v ≠ 0)
    (ht : 2*b^2-12*b*v^2*u+15*v^4*u^2 = 0) (hj : J = -(4/3)*v*b*(b-v^2*u)) :
    Law J v (top u v b) := by
  rw [hj]
  refine ⟨hv,?_⟩
  unfold top
  linear_combination (1192*b^2*v^6/27-1040*b*u*v^8/9+676*u^2*v^10/9)*ht

def rem (u v b : K) : K[X] :=
  C (27*top u v b*u^3)*X^8+
  C (-b^4+12*b^3*u*v^2+129*b^2*u^2*v^4-393*b*u^3*v^6+288*u^4*v^8)*X^4+
  C (64*b^3*v^3-192*b^2*u*v^5+192*b*u^2*v^7-64*u^3*v^9)*X^0

set_option maxHeartbeats 1600000 in
theorem cubic_dvd
    (hA : A = C (u^3)*X^9+C (3*v*u^2)*X^5+C b*X^1)
    (hB : 3*B = C (3*u^4)*X^12+C (12*v*u^3)*X^8+C (4*b*u+6*v^2*u^2)*X^4+
      C (4*v*(b-v^2*u))*X^0) :
    A ∣ 27*B^3-rem u v b := by
  let L := C (27*u^9)*X^27+C (243*u^8*v)*X^23+
    C (81*b*u^6+729*u^7*v^2)*X^19+C (486*b*u^5*v+729*u^6*v^3)*X^15+
    C (63*b^2*u^3+837*b*u^4*v^2-135*u^5*v^4)*X^11+
    C (189*b^2*u^2*v+360*b*u^3*v^3-459*u^4*v^5)*X^7+
    C (b^3+180*b^2*u*v^2-225*b*u^2*v^4+9*u^3*v^6)*X^3
  refine ⟨L,?_⟩
  rw [show 27*B^3=(3*B)^3 by ring,hB,hA]
  have hr : 27*top u v b = 3*v^3*(20*b^2-54*b*u*v^2+39*u^2*v^4) := by unfold top; ring
  simp only [rem,hr,L,map_add,map_sub,map_mul,map_pow,map_ofNat,map_neg]
  ring

theorem coefficient (ha : A.natDegree = 9) (hu : u ≠ 0)
    (hr : A ∣ 27*B^3-rem u v b) (hs : S.degree < 9) (hw : S.coeff 8 = w*u^3)
    (hd : A ∣ B^3-S) : w = top u v b := by
  have hv : A ∣ 27*S-rem u v b := by
    convert dvd_sub hr (dvd_mul_of_dvd_right hd 27) using 1
    ring
  have hz : 27*S-rem u v b = 0 := by
    by_contra hn
    have hh := natDegree_le_of_dvd hv hn
    have ht : (27*S-rem u v b).natDegree < 9 := by
      apply (natDegree_lt_iff_degree_lt hn).mpr
      apply (degree_lt_iff_coeff_zero _ 9).mpr
      intro i hi
      simp only [coeff_sub,coeff_ofNat_mul,(degree_lt_iff_coeff_zero S 9).mp hs i hi,
        rem,coeff_add,coeff_C_mul_X_pow]
      split_ifs <;> first | omega | ring
    omega
  have hh := congrArg (fun f : Polynomial K => f.coeff 8) hz
  simp only [coeff_sub,coeff_ofNat_mul,hw,rem,coeff_add,coeff_C_mul_X_pow,coeff_zero] at hh
  norm_num at hh
  apply mul_right_cancel₀ (pow_ne_zero 3 hu)
  linear_combination hh/27

theorem terminal (h : EndForm 3 4 3 4 A B u (4*J)) (hu : u ≠ 0) (hj : J ≠ 0)
    (hd : R.degree < 9) (hr : R.coeff 8 = v*A.coeff 9) (hv : A ∣ B-R)
    (hs : S.degree < 9) (hw : S.coeff 8 = w*A.coeff 9) (hg : A ∣ B^3-S) :
    Law J v w := by
  obtain ⟨p,hA,hB⟩ := Triple.presentation h hu hd hr hv
  rw [h.leadA] at hw
  rw [coefficient h.da hu (cubic_dvd hA hB) hs hw hg]
  exact law (p.law.ne hj) p.quad p.source

end J2.TripleTrace
