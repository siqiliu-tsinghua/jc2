module

public import J2.ThreeFives.Minors

/-! # A quintic with a square prefix cannot satisfy the sixteenth-order condition -/

@[expose] public section
noncomputable section
namespace J2.ThreeFives.Quintic
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {f g T B U : Polynomial K} {J : K}

/-- The first three terms of the expansion, scaled by eight. -/
def approx (T B : Polynomial K) :=
  8*T^5+20*X^4*B*T^3+15*X^8*B^2*T

omit [CharZero K] in
theorem truncation (T B : Polynomial K) :
    X^16 ∣ (approx T B)^2-64*(T^2+X^4*B)^5+40*X^12*B^3*T^4 := by
  refine ⟨-95*B^4*T^2-64*X^4*B^5,?_⟩
  unfold approx
  ring

theorem truncate_eq (h : GD.Jet 5 2 16 (T^2+X^4*B) g)
    (h0 : T.eval 0 = 1) (dT : T.natDegree ≤ 2) (dB : B.natDegree = 1)
    (dg : g.natDegree ≤ 12) : ∃ z : K, 8*g = approx T B+X^12*C z := by
  have hd : X^12 ∣ (8*g+approx T B)*(8*g-approx T B) := by
    obtain ⟨P,hP⟩ := h.agree
    obtain ⟨Q,hQ⟩ := truncation T B
    refine ⟨X^4*(64*P-Q)+40*B^3*T^4,?_⟩
    linear_combination 64*hP-hQ
  have hz : (8*g+approx T B).eval 0 ≠ 0 := by
    norm_num [approx,h.value,h0]
  obtain ⟨w,hw⟩ := (GD.xpow_cancel hz).mp hd
  have dw : w.natDegree = 0 := by
    have hv : (X^12*w).natDegree ≤ 12 := by
      rw [← hw]
      unfold approx
      compute_degree
      omega
    by_cases hw : w = 0
    · rw [hw,natDegree_zero]
    rw [mul_comm,natDegree_mul hw (by simp),natDegree_X_pow] at hv
    omega
  exact ⟨_,by rw [← eq_C_of_natDegree_eq_zero dw,← hw]; ring⟩

theorem cubic_conflict (h : GD.Jet 5 2 16 (T^2+X^4*B) g)
    (h0 : T.eval 0 = 1) (dT : T.natDegree ≤ 2) (dB : B.natDegree = 1)
    (dg : g.natDegree ≤ 12) : False := by
  obtain ⟨z,hz⟩ := truncate_eq h h0 dT dB dg
  have hd : X^16 ∣ X^12*(T^4*(16*C z*T-40*B^3)) := by
    obtain ⟨P,hP⟩ := h.agree
    obtain ⟨Q,hQ⟩ := truncation T B
    refine ⟨64*P-Q-40*C z*B*T^3-X^4*30*C z*B^2*T-X^8*(C z)^2,?_⟩
    have he : (8*g)^2 = (approx T B+X^12*C z)^2 := by rw [hz]
    unfold approx at hQ he
    linear_combination 64*hP-hQ-he
  rw [show 16 = 12+4 from rfl,pow_add,mul_dvd_mul_iff_left (by simp : (X:Polynomial K)^12 ≠ 0),
    GD.xpow_cancel (by rw [eval_pow,h0,one_pow]; exact one_ne_zero)] at hd
  have he := sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt hd (by
    rw [natDegree_X_pow]; compute_degree; omega))
  have hh : (40*B^3).natDegree = 3 := by
    rw [natDegree_mul (by norm_num) (pow_ne_zero _ (ne_zero_of_natDegree_gt (by omega : 0 < B.natDegree))),
      natDegree_ofNat,natDegree_pow,dB]
  rw [← he] at hh
  have hl : (16*C z*T).natDegree ≤ 2 := by compute_degree; omega
  omega

theorem impossible (h : Case 2 5 f g J) : False := by
  obtain ⟨x,y,b,t,he,ht⟩ := shape h
  have hp : GD.Jet 5 2 16 f g := by
    rw [GD.jet_iff (by decide) (by rw [← coeff_zero_eq_eval_zero,h.f0])
      (by rw [← coeff_zero_eq_eval_zero,h.g0]),h.equation]
    exact dvd_mul_of_dvd_right (pow_dvd_pow X (by decide)) _
  rw [he,rest] at hp
  exact cubic_conflict hp (by simp [initial]) (by unfold initial; compute_degree!)
    (natDegree_eq_of_le_of_coeff_ne_zero (by compute_degree!)
      (by simpa [coeff_add,coeff_C,coeff_C_mul,coeff_X] using ht))
    (by have := h.degrees; omega)

theorem exclude [IsAlgClosed K] {P Q H : Plane K} {z : K}
    (h : Branch P Q H z 56 2 5 40 16 8 3 8 5 5) : False := by
  obtain ⟨_,_,_,h⟩ := angular h rfl
  exact impossible h

end J2.ThreeFives.Quintic
