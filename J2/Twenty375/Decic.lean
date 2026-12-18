module

public import J2.FourAngle.Division

/-! # The sixth Laurent coefficient for decic slices -/

@[expose] public section
noncomputable section
namespace J2.Twenty375
open Polynomial FourAngle

variable {K : Type*} [Field K] [CharZero K] {A B S T U V F G R : K[X]} {u v : K}

omit [CharZero K] in
private theorem vanishing (h : S.natDegree = 5) (l : (S*R).natDegree ≤ 4) : R = 0 := by
  by_contra hn
  rw [natDegree_mul (by intro e; simp [e] at h) hn,h] at l
  omega

private theorem collapse (hs : S.natDegree = 5) (ht : T.natDegree ≤ 3)
    (hp : (2*(T*U)).natDegree ≤ 3) (hv : (4*S*U-3*T^2).natDegree ≤ 0) :
    U = 0 ∧ derivative T = 0 := by
  rw [← map_ofNat (C : K →+* K[X]) 2,natDegree_C_mul (by norm_num)] at hp
  have h₂ : T.natDegree ≤ 2 := by
    by_contra! hh
    have hd : T.natDegree = 3 := by omega
    have hl : U.natDegree ≤ 0 := strip hd (by decide) hp
    have he := natDegree_sub_le (4*S*U) (4*S*U-3*T^2)
    have : (4*S*U).natDegree ≤ 5 := by compute_degree; omega
    replace he := he.trans (max_le this (hv.trans (by decide)))
    rw [sub_sub_cancel,← map_ofNat (C : K →+* K[X]) 3,natDegree_C_mul (by norm_num),
      natDegree_pow,hd] at he
    omega
  have hu : U = 0 := by
    have he := natDegree_add_le (4*S*U-3*T^2) (3*T^2)
    replace he := he.trans (max_le (hv.trans (show 0 ≤ 4 by decide)) (by compute_degree; omega))
    rw [sub_add_cancel,mul_assoc,← map_ofNat (C : K →+* K[X]) 4,
      natDegree_C_mul (by norm_num)] at he
    exact vanishing hs he
  rw [hu,mul_zero,zero_sub,natDegree_neg,← map_ofNat (C : K →+* K[X]) 3,
    natDegree_C_mul (by norm_num),natDegree_pow] at hv
  exact ⟨hu,by rw [eq_C_of_natDegree_eq_zero (by omega : T.natDegree = 0),derivative_C]⟩

private theorem critical (hs : S.natDegree = 5) (ht : derivative T = 0)
    (ha : A = S^2+T) (hb : 2*B = 2*S*A+S*T)
    (hn : derivative A*F+derivative B*G ≠ 0)
    (hl : (derivative A*F+derivative B*G).natDegree ≤ 2) : False := by
  have ea : derivative A = 2*S*derivative S := by
    rw [ha,map_add,ht,add_zero,derivative_pow]; norm_num [map_ofNat]
  have eb : 2*derivative B = (2*A+4*S^2+T)*derivative S := by
    have e := congrArg derivative hb
    simp only [map_add,derivative_mul,derivative_ofNat,zero_mul,zero_add,ht,mul_zero,add_zero,ea] at e
    linear_combination e
  have hd : derivative S ∣ derivative A*F+derivative B*G := by
    refine ⟨C (2⁻¹:K) * (4*S*F+(2*A+4*S^2+T)*G),?_⟩
    apply mul_left_cancel₀ (show (2:K[X]) ≠ 0 by norm_num)
    have hi : 2*C (2⁻¹:K) = 1 := by rw [← map_ofNat C,← map_mul,mul_inv_cancel₀ (by norm_num),map_one]
    rw [ea]
    linear_combination G * eb - (derivative S*(4*S*F+(2*A+4*S^2+T)*G)) * hi
  have := natDegree_le_of_dvd hd hn
  rw [natDegree_derivative,hs] at this
  omega

/- The quotient of a degree fifteen companion by its decic has remainder
of degree nine. A smaller remainder would force both derivatives to be
multiples of the same quartic. -/
set_option maxHeartbeats 900000 in
theorem decic (ha : A.natDegree = 10) (hb : B.natDegree = 15)
    (hd : (B^2-A^3+C u*A+C v).natDegree ≤ 8)
    (hn : derivative A*F+derivative B*G ≠ 0)
    (hl : (derivative A*F+derivative B*G).natDegree ≤ 2)
    (hh : (B-S*A).natDegree ≤ 8) : False := by
  let H := B-S*A
  have hH : H.natDegree ≤ 8 := hh
  have he : B = S*A+H := by unfold H; ring
  have hs : S.natDegree = 5 := by
    have hm : (A*S).natDegree = 15 := by
      rw [mul_comm,eq_sub_of_add_eq he.symm,natDegree_sub_eq_left_of_natDegree_lt (by omega),hb]
    exact deg_of_product ha (by decide) hm
  let D := B^2-A^3
  let T := A-S^2
  let U := 2*H-S*T
  let V := 4*S*U-3*T^2
  let W := 2*(T*U)+S*(3*(V+4*C u))
  have hD : D.natDegree ≤ 10 := by
    have e := natDegree_sub_le (D+C u*A+C v) (C v)
    rw [add_sub_cancel_right] at e
    have h : (D+C u*A).natDegree ≤ 8 := e.trans (max_le hd (by simp))
    have l := natDegree_sub_le (D+C u*A) (C u*A)
    rw [add_sub_cancel_right] at l
    exact l.trans (max_le (by omega) (by compute_degree; omega))
  have hx : (2*S*H-A*T).natDegree ≤ 6 := by
    have hl : (A*(2*S*H-A*T)).natDegree ≤ 16 := by
      rw [show A*(2*S*H-A*T) = D-H^2 by unfold D T; rw [he]; ring]
      compute_degree; omega
    exact strip ha (by decide) hl
  have ht : T.natDegree ≤ 3 := by
    have hl : (A*T).natDegree ≤ 13 := by
      have := natDegree_sub_le (2*S*H) (2*S*H-A*T)
      rw [sub_sub_cancel] at this
      exact this.trans (max_le (by compute_degree; omega) (by omega))
    exact strip ha (by decide) hl
  have hu : U.natDegree ≤ 1 := by
    let R := 2*S*H-A*T
    have hr : R.natDegree ≤ 6 := hx
    have hl : (S*U).natDegree ≤ 6 := by
      rw [show S*U = R+T^2 by unfold U R T; ring]
      compute_degree; omega
    exact strip hs (by decide) hl
  have hv : V.natDegree ≤ 0 := by
    have hl : (S^2*V).natDegree ≤ 10 := by
      rw [show S^2*V = 4*D-U^2-6*S*T*U+4*T^3 by
        unfold V U D T; rw [he]; ring]
      compute_degree; omega
    exact strip (show (S^2).natDegree = 10 by rw [natDegree_pow,hs]) (by decide) hl
  have hw : W.natDegree ≤ 3 := by
    let E := B^2-A^3+C u*A+C v
    have hE : E.natDegree ≤ 8 := hd
    have hl : (S*W).natDegree ≤ 8 := by
      rw [show S*W = 12*E-12*C u*T-12*C v-4*T*V-3*U^2 by
        unfold W V U T E; rw [he]; ring]
      compute_degree; omega
    exact strip hs (by decide) hl
  have hz : 3*(V+4*C u) = 0 := by
    apply vanishing hs
    rw [show S*(3*(V+4*C u)) = W-2*(T*U) by unfold W; ring]
    compute_degree; omega
  unfold W at hw
  rw [hz,mul_zero,add_zero] at hw
  obtain ⟨hu₀,ht₀⟩ := collapse hs ht hw hv
  exact critical hs ht₀ (by unfold T; ring) (by unfold U at hu₀; rw [he]; linear_combination hu₀) hn hl

end J2.Twenty375
