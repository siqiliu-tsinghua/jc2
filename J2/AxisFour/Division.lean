module

public import J2.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.LinearCombination

/-! # Two polynomial divisions on an axis of degrees 2k and 3k -/

@[expose] public section
noncomputable section
namespace J2.AxisFour
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {p q T r A B D w : K[X]} {c : K} {k : ℕ}

omit [CharZero K] in
theorem division_with_remainder (hp : p.natDegree = 2*k) (hq : q.natDegree = 3*k) (hk : 0 < k)
    (hc : (q^2-p^3-C c*p).natDegree < 5*k) :
    ∃ T r : K[X], T.natDegree = k ∧ r.natDegree < k ∧ p = T^2+r ∧ (q-p*T).natDegree < 2*k := by
  let T := q/p
  let S := q%p
  have hs : S.natDegree < 2*k := by
    rw [← hp]
    exact natDegree_mod_lt q (by omega)
  have he : p*T = q-S := by
    rw [eq_sub_iff_add_eq,add_comm]
    exact EuclideanDomain.mod_add_div _ _
  have hh : (p*T).natDegree = 3*k := by
    rw [he,natDegree_sub_eq_left_of_natDegree_lt (by omega),hq]
  have h₁ : p ≠ 0 := ne_zero_of_natDegree_gt (show 0 < p.natDegree by omega)
  have h₂ : T ≠ 0 := right_ne_zero_of_mul
    (ne_zero_of_natDegree_gt (show 0 < (p*T).natDegree by omega))
  rw [natDegree_mul h₁ h₂] at hh
  have ht : T.natDegree = k := by omega
  refine ⟨T,p-T^2,ht,?_,by ring,by rwa [he,sub_sub_cancel]⟩
  have hl : (p^2*(p-T^2)).natDegree ≤ 5*k-1 := by
    rw [show p^2*(p-T^2) = S*(q+p*T)-(q^2-p^3-C c*p)-C c*p by
      linear_combination -(q+p*T)*he]
    have hd : (S*(q+p*T)).natDegree ≤ 5*k-1 := by compute_degree; omega
    exact (natDegree_sub_le ..).trans (max_le
      ((natDegree_sub_le ..).trans (max_le hd (by omega)))
      ((natDegree_C_mul_le ..).trans (by omega)))
  by_cases hz : p-T^2 = 0
  · rw [hz,natDegree_zero]; exact hk
  rw [natDegree_mul (pow_ne_zero _ h₁) hz,natDegree_pow,hp] at hl
  omega

omit [CharZero K] in
theorem division (hp : p.natDegree = 2*k) (hq : q.natDegree = 3*k) (hk : 0 < k)
    (hc : (q^2-p^3-C c*p).natDegree ≤ k) :
    ∃ T r : K[X], T.natDegree = k ∧ r.natDegree < k ∧ p = T^2+r := by
  obtain ⟨T,r,ht,hr,he,_⟩ := division_with_remainder (c := c) hp hq hk (by omega)
  exact ⟨T,r,ht,hr,he⟩

def error (T r A B : K[X]) (c : K) :=
  -(16*T^2*(3*B+4*C c)) + 8*r^3 - 72*r*B + 9*A^2 - 64*C c*r

structure Reduction (p q T r A B : K[X]) (c : K) (k : ℕ) : Prop where
  major : T.natDegree = k
  minor : r.natDegree < k
  quotient : A.natDegree ≤ k-2
  remainder : B.natDegree < k
  first : p = T^2+r
  second : 8*q = 8*T^3+12*T*r+3*A
  square : r^2 = T*A+B
  bound : (error T r A B c).natDegree ≤ k

theorem reduce (hp : p.natDegree = 2*k) (hq : q.natDegree = 3*k) (hk : 2 ≤ k)
    (hc : (q^2-p^3-C c*p).natDegree ≤ k) :
    ∃ T r A B, Reduction p q T r A B c k ∨ Reduction p (-q) T r A B c k := by
  obtain ⟨T,r,ht,hr,he⟩ := division hp hq (by omega) hc
  let A := r^2/T
  let B := r^2%T
  have he' : r^2 = T*A+B := by rw [add_comm]; exact (EuclideanDomain.mod_add_div _ _).symm
  have hb : B.natDegree < k := by
    rw [← ht]
    exact natDegree_mod_lt _ (by omega)
  have ha : A.natDegree ≤ k-2 := by
    by_cases h : A = 0
    · simp [h]
    have hd := natDegree_sub_le (r^2) B
    rw [show r^2-B = T*A by linear_combination he',
      natDegree_mul (ne_zero_of_natDegree_gt (show 0 < T.natDegree by omega)) h,
      natDegree_pow] at hd
    omega
  let W := 8*T^3+12*T*r+3*A
  have hw : W^2-64*p^3-64*C c*p = error T r A B c := by
    rw [he,error]
    unfold W
    linear_combination (-48*T^2-72*r)*he'
  have hu : ((8*q-W)*(8*q+W)).natDegree ≤ 3*k-1 := by
    rw [show (8*q-W)*(8*q+W) = 64*(q^2-p^3-C c*p)-error T r A B c by
      linear_combination -hw]
    apply (natDegree_sub_le ..).trans
    apply max_le
    · exact natDegree_mul_le.trans (by rw [natDegree_ofNat]; omega)
    unfold error
    compute_degree
    all_goals omega
  have hv : 8*q-W = 0 ∨ 8*q+W = 0 := by
    by_contra! hn
    rw [natDegree_mul hn.1 hn.2] at hu
    have hd := natDegree_add_le (8*q-W) (8*q+W)
    rw [show 8*q-W+(8*q+W) = C (16:K)*q by rw [map_ofNat]; ring,
      natDegree_C_mul (by norm_num : (16:K) ≠ 0),hq] at hd
    omega
  have hw' : (error T r A B c).natDegree ≤ k := by
    have hsq : W^2 = (8*q)^2 := by
      rcases hv with h|h
      · rw [sub_eq_zero.mp h]
      rw [show W = -(8*q) by linear_combination h,neg_sq]
    rw [← hw,hsq,show (8*q)^2-64*p^3-64*C c*p = 64*(q^2-p^3-C c*p) by ring]
    exact natDegree_mul_le.trans (by rw [natDegree_ofNat]; omega)
  refine ⟨T,r,A,B,?_⟩
  rcases hv with h|h
  · exact .inl ⟨ht,hr,ha,hb,he,sub_eq_zero.mp h,he',hw'⟩
  exact .inr ⟨ht,hr,ha,hb,he,by change 8*(-q) = W; linear_combination -h,he',hw'⟩

end J2.AxisFour
