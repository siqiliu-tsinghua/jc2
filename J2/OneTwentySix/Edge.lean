module

public import J2.OneTwentySix.Input

/-! # The two boundary projections and their source at degree 126 -/

@[expose] public section
noncomputable section
namespace J2

open MvPolynomial
variable {K : Type*} [Field K] {P Q : Plane K} {j i : ℕ} {w : Weight} {d : ℤ}

theorem faceCol_entry (hw : w 0 ≠ 0) (he : wt w (idx i j) = d) (P : Plane K) :
    (faceCol w d P).coeff j = entry P i j := by
  have hh := profile_coeff (homogeneous_face w d P) (by decide : (1:Fin 2) ≠ 0) hw he
  rw [idx_right,coeff_face,ite_eq_left he] at hh
  exact hh

theorem col_cross {a b : ℤ} (hp : IsWeightedHomogeneous w P a) (hq : IsWeightedHomogeneous w Q b) :
    (a:Polynomial K)*col P*Polynomial.derivative (col Q) -
      (b:Polynomial K)*col Q*Polynomial.derivative (col P) =
      (w 0:Polynomial K)*col (jac P Q) := by
  have h := congrArg col (euler_cross hp hq 1)
  simp only [flux,show (1:Fin 2) ≠ 0 by decide,ite_false,map_sub,map_mul,map_intCast,
    col_deriv,col_x,mul_one] at h
  exact h

def dilate (t u a : K) (P : Plane K) := C a*subst (C t*x K) (C u*y K) P

theorem Bound.dilate (hp : Bound w P d) (t u a : K) : Bound w (J2.dilate t u a P) d :=
  (hp.subst ((bound_x K w).C_mul t) ((bound_y K w).C_mul u)).C_mul a

theorem entry_dilate (t u a : K) (P : Plane K) (i j : ℕ) :
    entry (dilate t u a P) i j = a*(t^i*u^j)*entry P i j := by
  rw [dilate,entry_scale,entry,entry]
  conv_lhs => arg 2; rw [P.as_sum,map_sum,coeff_sum]
  conv_rhs => arg 2; rw [P.as_sum,coeff_sum]
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  have he : subst (C t*x K) (C u*y K) (monomial m (P.coeff m)) =
      monomial m (t^m 0*u^m 1*P.coeff m) := by
    rw [monomial_pair,monomial_pair,map_mul,map_mul,map_pow,map_pow,subst_x,subst_y,subst_C,
      mul_pow,mul_pow,← map_pow,← map_pow,map_mul,map_mul]
    ring
  rw [he,coeff_monomial,coeff_monomial]
  split
  · subst m; rw [idx_left,idx_right]; ring
  · simp

theorem jac_dilate {J : K} {n : ℕ} (h : jac P Q = C J*x K^n) (t u a b : K) :
    jac (dilate t u a P) (dilate t u b Q) = C (a*b*J*t^n*t*u)*x K^n := by
  rw [dilate,dilate,jac_C_mul_left,jac_C_mul_right,jac_subst,h,map_mul,map_pow,subst_C,subst_x,
    jac_C_mul_left,jac_C_mul_right,jac_x]
  simp only [y,pderiv_X_self,mul_pow,map_mul,map_pow]
  ring

namespace OneTwentySix

variable {e : ℕ} {z J : K}

structure Region (e : ℕ) (P : Plane K) : Prop where
  upper : Bound (dir 1 2) P (14*e)
  lower : Bound (dir 3 (-2)) P (2*e)

def endRow (e : ℕ) (P : Plane K) := faceCol (dir 3 (-2)) (2*e) P

theorem endRow_coeff (P : Plane K) (he : 3*i = 2*e+2*j) :
    (endRow e P).coeff j = entry P i j :=
  faceCol_entry (by decide : dir 3 (-2) 0 ≠ 0) (by
    rw [wt_dir,idx_left,idx_right]
    omega) _

theorem Region.support (hp : Region e P) (hc : (endRow e P).coeff j ≠ 0) :
    ∃ i : ℕ, 3*i = 2*e+2*j ∧ i+2*j ≤ 14*e := by
  obtain ⟨m,hm,he⟩ := profile_hit (i := 1) hc
  obtain ⟨hm',hh⟩ := mem_face_iff.mp hm
  have ht := hp.upper _ hm'
  rw [wt_dir,he] at hh ht
  exact ⟨m 0,by omega,by omega⟩

theorem equation (hp : Region 2 P) (hq : Region 3 Q) (hj : jac P Q = C J*x K^3) :
    4*endRow 2 P*Polynomial.derivative (endRow 3 Q) -
      6*endRow 3 Q*Polynomial.derivative (endRow 2 P) = 3*Polynomial.C J := by
  have h := col_cross (homogeneous_face (dir 3 (-2)) (2*↑(2:ℕ)) P)
    (homogeneous_face (dir 3 (-2)) (2*↑(3:ℕ)) Q)
  rw [← hp.lower.face_jac hq.lower,hj] at h
  have hc : IsWeightedHomogeneous (dir 3 (-2)) (C J*x K^3) 9 :=
    (show IsWeightedHomogeneous (dir 3 (-2)) (C J*x K^3) (0+3 • dir 3 (-2) 0)
      from (isWeightedHomogeneous_C _ _).mul ((isWeightedHomogeneous_X K _ 0).pow 3))
  change _ = _*col (face (dir 3 (-2)) 9 (C J*x K^3)) at h
  rw [hc.weightedHomogeneousComponent_same,map_mul,map_pow,col_x,col_C,one_pow,mul_one] at h
  norm_num [endRow,faceCol] at h ⊢
  exact h

end OneTwentySix
end J2
