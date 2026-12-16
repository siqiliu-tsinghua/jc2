module

public import J2.GD.TerminalGap

/-! # Consecutive vanishing moments of a weighted terminal square root -/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial

variable {K : Type*} [Field K] {A B D F U T P Q : K[X]} {u L : K}
  {k m b l : ℕ}

/-- The first l coefficients at infinity of B/A vanish. -/
def QuietAtInfinity (A B : K[X]) (l : ℕ) : Prop :=
  ∀ j < l, ∃ R : K[X], R.degree < A.natDegree ∧ R.coeff (A.natDegree-1) = 0 ∧
    A ∣ X^j*B-R

theorem QuietAtInfinity.bound (h : QuietAtInfinity A B l) (hl : l < A.natDegree) :
    (B % A).natDegree+l < A.natDegree := by
  let W := B % A
  have hw : W.natDegree < A.natDegree := natDegree_mod_lt B (by omega)
  by_contra! he
  let j := A.natDegree-1-W.natDegree
  have hj : j+W.natDegree = A.natDegree-1 := by unfold j; omega
  have hn : W ≠ 0 := by
    change A.natDegree ≤ W.natDegree+l at he
    intro hz
    rw [hz,natDegree_zero] at he
    omega
  change A.natDegree ≤ W.natDegree+l at he
  obtain ⟨R,hd,hc,hr⟩ := h j (by omega)
  have ha : A ∣ X^j*W-R := by
    have hh : A ∣ B-W := ⟨B/A,by unfold W; linear_combination -(EuclideanDomain.mod_add_div B A)⟩
    convert dvd_sub hr (dvd_mul_of_dvd_right hh (X^j)) using 1
    ring
  have hm : (X^j*W).natDegree = A.natDegree-1 := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hn,natDegree_X_pow,hj]
  have ht : X^j*W = R := by
    have hd' : R.natDegree < A.natDegree := by
      by_cases hz : R = 0
      · rw [hz,natDegree_zero]; omega
      rw [degree_eq_natDegree hz] at hd
      exact_mod_cast hd
    by_contra hx
    have := natDegree_le_of_dvd ha (sub_ne_zero.mpr hx)
    have := natDegree_sub_le (X^j*W) R
    omega
  rw [← ht,← hm,coeff_natDegree,leadingCoeff_eq_zero] at hc
  exact mul_ne_zero (pow_ne_zero _ X_ne_zero) hn hc

variable [CharZero K]

private theorem close_squares (h : (P^2-Q^2).natDegree < P.natDegree) :
    P^2-Q^2 = 0 := by
  rw [sq_sub_sq] at h ⊢
  by_contra hn
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at h
  have he := natDegree_add_le (P+Q) (P-Q)
  rw [show P+Q+(P-Q) = 2*P by ring,natDegree_mul (by norm_num) (by
    intro he; rw [he,natDegree_zero] at h; omega),natDegree_ofNat] at he
  omega

omit [CharZero K] in
/-- T is the polynomial part of D B/A. The defect F = D² A - T² is small. -/
private theorem estimate (ha : A.natDegree = 2*k) (hb : B.natDegree = 3*k)
    (hd : D.natDegree = m) (hn : D ≠ 0) (hg : (B^2-A^3).natDegree = k+1)
    (hu : U.natDegree+l < 2*k) (hv : D*B = A*T+U)
    (hs : 3*m+1 < 2*k) (hl : k+m < 2*(l+1)) :
    T.natDegree = k+m ∧ 2*(D^2*A-T^2).natDegree < k+m := by
  have hA : A ≠ 0 := by intro h; simp [h] at ha; omega
  have hB : B ≠ 0 := by intro h; simp [h] at hb; omega
  have hw : (D*B).natDegree = m+3*k := by rw [natDegree_mul hn hB,hd,hb]
  have ht : T.natDegree = k+m := by
    have hx : (A*T).natDegree = m+3*k := by
      rw [eq_sub_of_add_eq hv.symm,natDegree_sub_eq_left_of_natDegree_lt (by omega),hw]
    have hT : T ≠ 0 := by intro h; rw [h,mul_zero,natDegree_zero] at hx; omega
    rw [natDegree_mul hA hT] at hx
    omega
  refine ⟨ht,?_⟩
  by_cases hf : D^2*A-T^2 = 0
  · rw [hf,natDegree_zero]; omega
  have he : 2*(A^2*(D^2*A-T^2)).natDegree < 8*k+(k+m) := by
    rw [show A^2*(D^2*A-T^2) = (D*B+A*T)*U-D^2*(B^2-A^3) by
      linear_combination (D*B+A*T)*hv]
    have hz := natDegree_sub_le ((D*B+A*T)*U) (D^2*(B^2-A^3))
    have hi : ((D*B+A*T)*U).natDegree ≤ (m+3*k)+U.natDegree := by compute_degree; omega
    have hj := natDegree_mul_le (p := D^2) (q := B^2-A^3)
    rw [natDegree_pow,hd,hg] at hj
    omega
  rw [natDegree_mul (pow_ne_zero _ hA) hf,natDegree_pow,ha] at he
  omega

private theorem balance (hb : B.natDegree = 3*k) (hd : D.natDegree = m) (hn : D ≠ 0)
    (hg : (B^2-A^3).natDegree = k+1) (ht : T.natDegree = k+m)
    (hs : 3*m+1 < 2*k) (hf : 2*F.natDegree < k+m) (he : F = D^2*A-T^2) :
    F ≠ 0 ∧ 2*F.natDegree+k = 4*m+1 := by
  have hB : B ≠ 0 := by intro h; simp [h] at hb; omega
  have hT : T ≠ 0 := by intro h; simp [h] at ht; omega
  have hG : B^2-A^3 ≠ 0 := by intro h; simp [h] at hg
  have hp : (2*D^3*B).natDegree = 3*(k+m) := by
    have hn' := mul_ne_zero (by norm_num : (2:K[X]) ≠ 0) (pow_ne_zero 3 hn)
    rw [natDegree_mul hn' hB,natDegree_mul (by norm_num) (pow_ne_zero _ hn),
      natDegree_ofNat,natDegree_pow,hd,hb]
    omega
  have hr : (4*D^6*(B^2-A^3)).natDegree = 6*m+(k+1) := by
    have hn' := mul_ne_zero (by norm_num : (4:K[X]) ≠ 0) (pow_ne_zero 6 hn)
    rw [natDegree_mul hn' hG,natDegree_mul (by norm_num) (pow_ne_zero _ hn),
      natDegree_ofNat,natDegree_pow,hd,hg,zero_add]
  have hw : (3*T^2+4*F).natDegree = 2*(k+m) := by
    have hl : (3*T^2).natDegree = 2*(k+m) := by
      rw [natDegree_mul (by norm_num) (pow_ne_zero _ hT),natDegree_ofNat,natDegree_pow,ht,zero_add]
    have hu : (4*F).natDegree ≤ F.natDegree := by compute_degree
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega),hl]
  have hv : (2*D^3*B)^2-(2*T^3+3*T*F)^2 = 4*D^6*(B^2-A^3)+F^2*(3*T^2+4*F) := by
    rw [he]
    ring
  have hx : (2*D^3*B)^2-(2*T^3+3*T*F)^2 = 0 := by
    apply close_squares
    rw [hv,hp]
    have hz := natDegree_mul_le (p := F^2) (q := 3*T^2+4*F)
    rw [natDegree_pow] at hz
    exact (natDegree_add_le _ _).trans_lt (max_lt (by omega) (by omega))
  rw [hv,add_eq_zero_iff_eq_neg] at hx
  rw [hx,natDegree_neg] at hr
  have hn' : F ≠ 0 := by intro hz; simp [hz] at hr
  rw [natDegree_mul (pow_ne_zero 2 hn') (by
    intro hz; rw [hz,natDegree_zero] at hw; omega),natDegree_pow,hw] at hr
  exact ⟨hn',by omega⟩

/-- Weighted square-root obstruction. No separation or squarefreeness
of the roots of the weight D is required. -/
theorem weighted_sqrt (h : EndForm 2 3 k b A B u L) (hL : L ≠ 0)
    (hd : D.natDegree = m) (hn : D ≠ 0) (hq : QuietAtInfinity A (D*B) l)
    (hs : 3*m+1 < 2*k) (hl : k+m < 2*(l+1)) (hu : l < 2*k) :
    let T := (D*B)/A
    let F := D^2*A-T^2
    F ≠ 0 ∧ 2*F.natDegree+k = 4*m+1 := by
  have hg := (h.power_gap (by decide) (by decide) (by omega) hL).2
  rw [h.da,h.db] at hg
  have he : (B^2-A^3).natDegree = k+1 := by omega
  have hv := hq.bound (by rw [h.da]; exact hu)
  rw [h.da] at hv
  have hw : D*B = A*((D*B)/A)+(D*B)%A := by rw [add_comm,EuclideanDomain.mod_add_div]
  obtain ⟨ht,hf⟩ := estimate h.da h.db hd hn he hv hw hs hl
  exact balance h.db hd hn he ht hs hf rfl

end J2.GD
