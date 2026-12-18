module

public import J2.FivePair.Mother

/-! # The two final rows of the clock at the light position -/

@[expose] public section
noncomputable section
namespace J2.Sixteen380
open Polynomial

variable {K : Type*} [Field K] {L : K[X]} {x y z : K}

def cubic (x y z : K) : K[X] := C 1*X^0+C x*X^1+C y*X^2+C z*X^3

def ninth (x y z : K) :=
  768*x^9 - 10752*x^7*y + 17024*x^6*z + 55216*x^5*y^2 - 157120*x^4*y*z
    - 127440*x^3*y^3 + 112704*x^3*z^2 + 535248*x^2*y^2*z + 83399*x*y^4
    - 906048*x*y*z^2 - 237192*y^3*z + 757248*z^3

def tenth (x y z : K) :=
  -39936*x^10 + 587520*x^8*y - 866304*x^7*z - 3252480*x^6*y^2 + 8591744*x^5*y*z
    + 8453200*x^4*y^3 - 5349120*x^4*z^2 - 32587840*x^3*y^2*z - 8062500*x^2*y^4
    + 48073536*x^2*y*z^2 + 28429872*x*y^3*z - 29317632*x*z^3 + 1269359*y^5
    - 30113856*y^2*z^2

private theorem shift_coeff (L : K[X]) (c : K) (d i : ℕ) :
    (C c*X^d*L).coeff i = c*(if d ≤ i then L.coeff (i-d) else 0) := by
  rw [mul_assoc,coeff_C_mul,coeff_X_pow_mul']

private theorem diff_coeff (L : K[X]) (i : ℕ) :
    (X*derivative L).coeff i = L.coeff i*i := by
  cases i
  · simp
  rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]

set_option maxHeartbeats 800000 in
theorem clock_rows [CharZero K] (hd : L.natDegree ≤ 8)
    (h : FivePair.Relation (cubic x y z) X L (-1)) :
    ninth x y z = 0 ∧ tenth x y z = 0 := by
  have he : (C 1*X^0+C (-10*x)*X^1+C (-21*y)*X^2+C (-32*z)*X^3)*L+
      C 4*(cubic x y z*(X*derivative L)) = C 1 := by
    unfold FivePair.Relation cubic at h
    simp only [cubic,derivative_add,derivative_C_mul,derivative_X_pow,derivative_X,
      map_mul,map_ofNat,map_one,map_neg] at h ⊢
    norm_num [map_ofNat] at h ⊢
    linear_combination -h
  have row (i : ℕ) := congrArg (fun p => coeff p i) he
  simp only [cubic,add_mul,coeff_add,coeff_C_mul,shift_coeff,diff_coeff,coeff_C] at row
  have e0 : L.coeff 0 =
      1 := by
    have h := row 0
    norm_num at h
    linear_combination h
  have e1 : L.coeff 1 =
      2*x := by
    have h := row 1
    norm_num at h
    rw [e0] at h
    linear_combination h/5
  have e2 : L.coeff 2 =
      4*x^2/3 + 7*y/3 := by
    have h := row 2
    norm_num at h
    rw [e1,e0] at h
    linear_combination h/9
  have e3 : L.coeff 3 =
      8*x^3/39 + 116*x*y/39 + 32*z/13 := by
    have h := row 3
    norm_num at h
    rw [e2,e1,e0] at h
    linear_combination h/13
  have e4 : L.coeff 4 =
      -16*x^4/663 + 148*x^2*y/221 + 664*x*z/221 + 91*y^2/51 := by
    have h := row 4
    norm_num at h
    rw [e3,e2,e1] at h
    linear_combination h/17
  have e5 : L.coeff 5 =
      32*x^5/4641 - 160*x^3*y/1547 + 3088*x^2*z/4641 + 3550*x*y^2/4641 + 1016*y*z/273 := by
    have h := row 5
    norm_num at h
    rw [e4,e3,e2] at h
    linear_combination h/21
  have e6 : L.coeff 6 =
      -64*x^6/23205 + 848*x^4*y/23205 - 2368*x^3*z/23205 - 3992*x^2*y^2/23205
      + 34616*x*y*z/23205 + 91*y^3/255 + 128*z^2/65 := by
    have h := row 6
    norm_num at h
    rw [e5,e4,e3] at h
    linear_combination h/25
  have e7 : L.coeff 7 =
      128*x^7/96135 - 3904*x^5*y/224315 + 1152*x^4*z/32045 + 53488*x^3*y^2/672945
      - 220544*x^2*y*z/672945 - 32728*x*y^3/224315 + 22656*x*z^2/32045
      + 149768*y^2*z/134589 := by
    have h := row 7
    norm_num at h
    rw [e6,e5,e4] at h
    linear_combination h/29
  have e8 : L.coeff 8 =
      -256*x^8/352495 + 10304*x^6*y/1057485 - 126592*x^5*z/7402395
      - 9872*x^4*y^2/211497 + 1113536*x^3*y*z/7402395 + 100696*x^2*y^3/1057485
      - 1063616*x^2*z^2/7402395 - 1145968*x*y^2*z/2467465 - 91*y^4/2805
      + 17632*y*z^2/15015 := by
    have h := row 8
    norm_num at h
    rw [e7,e6,e5] at h
    linear_combination h/33
  have e9 : L.coeff 9 =
      512*x^9/1185665 - 7168*x^7*y/1185665 + 34048*x^6*z/3556995 + 224*x^5*y^2/7215
      - 62848*x^4*y*z/711399 - 16992*x^3*y^3/237133 + 75136*x^3*z^2/1185665
      + 356832*x^2*y^2*z/1185665 + 166798*x*y^4/3556995 - 46464*x*y*z^2/91205
      - 158128*y^3*z/1185665 + 1024*z^3/2405 := by
    have h := row 9
    norm_num at h
    rw [e8,e7,e6] at h
    linear_combination h/37
  have e10 : L.coeff 10 =
      -1024*x^10/3739405 + 2304*x^8*y/571909 - 288768*x^7*z/48612265
      - 216832*x^6*y^2/9722453 + 8591744*x^5*y*z/145836795
      + 1690640*x^4*y^3/29167359 - 356608*x^4*z^2/9722453
      - 6517568*x^3*y^2*z/29167359 - 537500*x^2*y^4/9722453
      + 16024512*x^2*y*z^2/48612265 + 9476624*x*y^3*z/48612265
      - 9772544*x*z^3/48612265 + 91*y^5/10455 - 271296*y^2*z^2/1313845 := by
    have h := row 10
    norm_num at h
    rw [e9,e8,e7] at h
    linear_combination h/41
  rw [coeff_eq_zero_of_natDegree_lt (by omega : L.natDegree < 9)] at e9
  rw [coeff_eq_zero_of_natDegree_lt (by omega : L.natDegree < 10)] at e10
  constructor
  · unfold ninth
    linear_combination -3556995*e9/2
  unfold tenth
  linear_combination -145836795*e10

end J2.Sixteen380
