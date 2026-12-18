module

public import J2.FourAngle.Division

/-! # Remainders for the monic decic and its degree fifteen companion -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial

variable {K : Type*} [Field K] {A B Z Y D S H T U V W F G R : K[X]}
    {J u v ν r ω θ a b c d e m n h k t l w : K}


open GD FourAngle

theorem split_monic (ha : A.natDegree = 10) (hb : B.natDegree = 15)
    (h₁ : A.coeff 10 = 1) (h₂ : B.coeff 15 = 1) :
    ∃ S H, S.natDegree = 5 ∧ S.coeff 5 = 1 ∧ H.natDegree ≤ 9 ∧ B = S*A+H := by
  have hr := natDegree_mod_lt B (show A.natDegree ≠ 0 by omega)
  have he : B = B/A*A+B%A := by rw [mul_comm,add_comm,EuclideanDomain.mod_add_div]
  have hx : (A*(B/A)).natDegree = 15 := by
    rw [mul_comm,eq_sub_of_add_eq he.symm,natDegree_sub_eq_left_of_natDegree_lt (by omega),hb]
  have hu : (B/A).natDegree = 5 := deg_of_product ha (by decide) hx
  refine ⟨B/A,B%A,hu,?_,by omega,he⟩
  have hh : (B/A*A).coeff 15 = 1 := by
    rw [eq_sub_of_add_eq he.symm,coeff_sub,coeff_eq_zero_of_natDegree_lt
      (show (B%A).natDegree < 15 by omega),sub_zero,h₂]
  rw [show 15 = 5+10 by decide,coeff_mul_add_eq_of_natDegree_le hu.le ha.le,h₁,mul_one] at hh
  exact hh

structure Rows (A B S T U V W : K[X]) (J : K) : Prop where
  da : A.natDegree = 10
  ca : A.coeff 10 = 1
  ds : S.natDegree = 5
  cs : S.coeff 5 = 1
  dt : T.natDegree ≤ 4
  du : U.natDegree ≤ 3
  dv : V.natDegree ≤ 2
  dw : W.natDegree ≤ 1
  eqT : A = S^2+T
  eqU : 2*B = 2*S*A+S*T+U
  eqV : V = 4*S*U-3*T^2
  eqW : W = 2*T*U+3*S*V
  value : -2*(S*W+4*T*V+3*U^2).coeff 6 = J
  nonzero : J ≠ 0

variable [CharZero K]

private theorem gap_top (h : EndForm 2 3 5 1 A B 1 J) (hj : J ≠ 0) :
    (B^2-A^3).natDegree = 6 ∧ -24*(B^2-A^3).coeff 6 = J := by
  have he := (h.power_gap (by decide) (by decide) (by decide) hj).2
  have ha : A.natDegree = 10 := h.da
  have hb : B.natDegree = 15 := h.db
  have hd : (B^2-A^3).natDegree = 6 := by omega
  have hm : A.leadingCoeff = 1 := by rw [leadingCoeff,h.da,h.leadA,one_pow]
  have hn : B.coeff 15 = 1 := h.leadB.trans (one_pow _)
  have hf : theta 3 2 A B = X*(-C J) := by
    rw [theta_eq]
    linear_combination -X*h.eqn
  have hh := theta_top 3 1 A (B^2-A^3)
  rw [theta_power _ _ 3 (by decide : 0 < 2),hf,show 2-1 = 1 by decide,pow_one,ha,hd,hm,
    show 10+6 = 15+1 by decide,mul_comm,mul_assoc,coeff_X_mul,neg_mul,coeff_neg,coeff_C_mul,
    hn,leadingCoeff,hd] at hh
  norm_num [-coeff_sub] at hh
  exact ⟨hd,by linear_combination hh⟩

set_option maxHeartbeats 900000 in
theorem rows (h : EndForm 2 3 5 1 A B 1 J) (hj : J ≠ 0) :
    ∃ S T U V W, Rows A B S T U V W J := by
  obtain ⟨hf,hj'⟩ := gap_top h hj
  have ha : A.natDegree = 10 := h.da
  have h₁ : A.coeff 10 = 1 := h.leadA.trans (one_pow _)
  obtain ⟨S,H,hs,cs,hh,he⟩ := split_monic ha h.db h₁ (h.leadB.trans (one_pow _))
  let D := B^2-A^3
  let T := A-S^2
  let U := 2*H-S*T
  let V := 4*S*U-3*T^2
  let W := 2*T*U+3*S*V
  have hD : D.natDegree = 6 := hf
  have hd : (A*(2*S*H-A*T)).natDegree ≤ 18 := by
    rw [show A*(2*S*H-A*T) = D-H^2 by unfold D T; rw [he]; ring]
    compute_degree; omega
  have hx : (2*S*H-A*T).natDegree ≤ 8 := strip ha (by decide) hd
  have ht : T.natDegree ≤ 4 := by
    have hl : (A*T).natDegree ≤ 14 := by
      have := natDegree_sub_le (2*S*H) (2*S*H-A*T)
      rw [sub_sub_cancel] at this
      exact this.trans (max_le (by compute_degree; omega) (by omega))
    exact strip ha (by decide) hl
  have hu : U.natDegree ≤ 3 := by
    let R := 2*S*H-A*T
    have hr : R.natDegree ≤ 8 := hx
    have hl : (S*U).natDegree ≤ 8 := by
      rw [show S*U = R+T^2 by unfold U R T; ring]
      compute_degree; omega
    exact strip hs (by decide) hl
  have hv : V.natDegree ≤ 2 := by
    have hl : (S^2*V).natDegree ≤ 12 := by
      rw [show S^2*V = 4*D-U^2-6*S*T*U+4*T^3 by
        unfold V U D T; rw [he]; ring]
      compute_degree; omega
    exact strip (show (S^2).natDegree = 10 by rw [natDegree_pow,hs]) (by decide) hl
  have hw : S*W+4*T*V+3*U^2 = 12*D := by unfold W V U D T; rw [he]; ring
  have hw' : W.natDegree ≤ 1 := by
    have hl : (S*W).natDegree ≤ 6 := by
      rw [eq_sub_of_add_eq (eq_sub_of_add_eq hw)]
      compute_degree; omega
    exact strip hs (by decide) hl
  refine ⟨S,T,U,V,W,ha,h₁,hs,cs,ht,hu,hv,hw',by unfold T; ring,
    by unfold U; rw [he]; ring,rfl,rfl,?_,hj⟩
  rw [hw,coeff_ofNat_mul]
  unfold D
  linear_combination hj'

end J2.Orbit363
