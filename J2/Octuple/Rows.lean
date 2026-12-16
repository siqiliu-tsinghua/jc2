module

public import J2.Eightfold.Sum

/-! # The three terminal coefficients of an eightfold crossing -/

@[expose] public section
noncomputable section
namespace J2.Octuple
open Polynomial Residue Poles Eightfold Eightfold.Angle

variable {K : Type*} [Field K] {A B R : K[X]} {a b t d e u L c v : K}

/-- Coefficients of B needed for the first seven residues of B/A. -/
structure Rows (B : K[X]) (u a b t d e : K) : Prop where
  g0 : B.coeff 24 = u^3
  g1 : B.coeff 21 = u^3*(3*a)
  g2 : B.coeff 18 = u^3*(3*(a^2+b))
  g3 : B.coeff 15 = u^3*(a^3+6*a*b+3*t)
  g4 : B.coeff 12 = u^3*(3*(a^2*b+2*a*t+b^2+d))
  g5 : B.coeff 9 = u^3*(3*(a^2*t+a*b^2+a*d+2*b*t+e))

theorem rows [CharZero K] (h : EndForm 2 3 8 3 A B u L) (hu : u ≠ 0)
    (ha : A = form u a b t d e) : Rows B u a b t d e ∧ System a b t d e u L := by
  obtain ⟨g1,g2,g3,hs⟩ := compute h hu ha
  have hg (j : ℕ) (hj : 24 < j) : B.coeff j = 0 :=
    coeff_eq_zero_of_natDegree_lt (h.db.trans_lt hj)
  have g0 : B.coeff 24 = u^3 := h.leadB
  have g4 : B.coeff 12 = u^3*(3*(a^2*b+2*a*t+b^2+d)) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hu)
    have eq := Angle.row h ha 28
    norm_num [part,g3,g2,g1,g0,hg] at eq
    linear_combination -eq/24
  refine ⟨⟨g0,g1,g2,g3,g4,?_⟩,hs⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hu)
  have eq := Angle.row h ha 25
  norm_num [part,g4,g3,g2,g1,g0] at eq
  linear_combination -eq/30

/-- The root factors are kept inside c so the same calculation applies
to each of the two diagonal blocks. -/
def Trace (A B : K[X]) (c : K) (j : ℕ) (v : K) : Prop :=
  ∃ R : K[X], R.degree < 16 ∧ R.coeff 15 = v*A.coeff 16 ∧ A ∣ C c*(X^j*B)-R

private theorem trace_aux {j : ℕ} {T : K[X]} (h : EndForm 2 3 8 3 A B u L)
    (hd : R.degree < 16) (hT : C c*(X^j*B)-R = A*T) : T.natDegree ≤ 8+j := by
  by_cases ht : T = 0
  · simp [ht]
  have h₁ : A ≠ 0 := by intro hz; have := h.da; simp [hz] at this
  have h₂ := natDegree_sub_le (C c*(X^j*B)) R
  have h₃ := natDegree_le_iff_degree_le.mpr (show R.degree ≤ ↑(16:ℕ) by exact hd.le)
  have hp : (C c*(X^j*B)).natDegree ≤ (C c).natDegree+(X^j*B).natDegree := natDegree_mul_le
  have hq : (X^j*B).natDegree ≤ (X^j : K[X]).natDegree+B.natDegree := natDegree_mul_le
  rw [natDegree_X_pow,h.db] at hq
  rw [natDegree_C] at hp
  rw [hT,natDegree_mul h₁ ht,h.da] at h₂
  omega

set_option maxHeartbeats 750000 in
theorem trace0 (h : EndForm 2 3 8 3 A B u L) (hu : u ≠ 0)
    (ha : A = form u a b t d e) (g : Rows B u a b t d e)
    (hv : Trace A B c 0 v) : v = c*u*t := by
  obtain ⟨R,hd,hr,T,hT⟩ := hv
  have hdeg : T.natDegree ≤ 8 := trace_aux h hd hT
  have ht (j : ℕ) (hj : 8 < j) : T.coeff j = 0 :=
    coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hj)
  have hb := (degree_lt_iff_coeff_zero R 16).mp hd
  have hl : A.coeff 16 = u^2 := h.leadA
  rw [hl] at hr
  rw [ha,form] at hT
  have H0 := congrArg (fun p => coeff p 15) hT
  have H1 := congrArg (fun p => coeff p 18) hT
  have H2 := congrArg (fun p => coeff p 21) hT
  have H3 := congrArg (fun p => coeff p 24) hT
  simp only [coeff_sub,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_pow_mul'] at H0 H1 H2 H3
  norm_num [ht,hb,hr,g.g0,g.g1,g.g2,g.g3] at H0 H1 H2 H3
  apply mul_left_cancel₀ (pow_ne_zero 2 hu)
  linear_combination -H0 - (-2*a)*H1
    - (3*a^2 - 2*b)*H2
    - (-4*a^3 + 6*a*b - 2*t)*H3

set_option maxHeartbeats 750000 in
theorem trace3 (h : EndForm 2 3 8 3 A B u L) (hu : u ≠ 0)
    (ha : A = form u a b t d e) (g : Rows B u a b t d e)
    (hv : Trace A B c 3 v) : v = c*u*d := by
  obtain ⟨R,hd,hr,T,hT⟩ := hv
  have hdeg : T.natDegree ≤ 11 := trace_aux h hd hT
  have ht (j : ℕ) (hj : 11 < j) : T.coeff j = 0 :=
    coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hj)
  have hb := (degree_lt_iff_coeff_zero R 16).mp hd
  have hl : A.coeff 16 = u^2 := h.leadA
  rw [hl] at hr
  rw [ha,form] at hT
  have H0 := congrArg (fun p => coeff p 15) hT
  have H1 := congrArg (fun p => coeff p 18) hT
  have H2 := congrArg (fun p => coeff p 21) hT
  have H3 := congrArg (fun p => coeff p 24) hT
  have H4 := congrArg (fun p => coeff p 27) hT
  simp only [coeff_sub,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_pow_mul'] at H0 H1 H2 H3 H4
  norm_num [ht,hb,hr,g.g0,g.g1,g.g2,g.g3,g.g4] at H0 H1 H2 H3 H4
  apply mul_left_cancel₀ (pow_ne_zero 2 hu)
  linear_combination -H0 - (-2*a)*H1
    - (3*a^2 - 2*b)*H2
    - (-4*a^3 + 6*a*b - 2*t)*H3
    - (5*a^4 - 12*a^2*b + 6*a*t + 3*b^2 - 2*d)*H4

set_option maxHeartbeats 750000 in
theorem trace6 (h : EndForm 2 3 8 3 A B u L) (hu : u ≠ 0)
    (ha : A = form u a b t d e) (g : Rows B u a b t d e)
    (hv : Trace A B c 6 v) : v = c*u*(e-a*d) := by
  obtain ⟨R,hd,hr,T,hT⟩ := hv
  have hdeg : T.natDegree ≤ 14 := trace_aux h hd hT
  have ht (j : ℕ) (hj : 14 < j) : T.coeff j = 0 :=
    coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hj)
  have hb := (degree_lt_iff_coeff_zero R 16).mp hd
  have hl : A.coeff 16 = u^2 := h.leadA
  rw [hl] at hr
  rw [ha,form] at hT
  have H0 := congrArg (fun p => coeff p 15) hT
  have H1 := congrArg (fun p => coeff p 18) hT
  have H2 := congrArg (fun p => coeff p 21) hT
  have H3 := congrArg (fun p => coeff p 24) hT
  have H4 := congrArg (fun p => coeff p 27) hT
  have H5 := congrArg (fun p => coeff p 30) hT
  simp only [coeff_sub,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_pow_mul'] at H0 H1 H2 H3 H4 H5
  norm_num [ht,hb,hr,g.g0,g.g1,g.g2,g.g3,g.g4,g.g5] at H0 H1 H2 H3 H4 H5
  apply mul_left_cancel₀ (pow_ne_zero 2 hu)
  linear_combination -H0 - (-2*a)*H1
    - (3*a^2 - 2*b)*H2
    - (-4*a^3 + 6*a*b - 2*t)*H3
    - (5*a^4 - 12*a^2*b + 6*a*t + 3*b^2 - 2*d)*H4
    - (-6*a^5 + 20*a^3*b - 12*a^2*t - 12*a*b^2 + 8*a*d + 6*b*t - 2*e)*H5

theorem separated [CharZero K] (h : System a b t d e u L) (hn : L ≠ 0) :
    t*(e-a*d)-d^2 ≠ 0 := by
  obtain ⟨ht,hd⟩ := h.nonzero hn
  obtain ⟨l,hl⟩ : ∃ l : K, d = -l*t :=
    ⟨-(d/t),by rw [neg_neg,div_mul_cancel₀ _ ht]⟩
  have hl' : l ≠ 0 := by intro hz; simp [hz,hd] at hl
  subst d
  obtain ⟨a,rfl⟩ : _ ∣ a := (isUnit_iff_ne_zero.mpr hl').dvd
  obtain ⟨b,rfl⟩ : _ ∣ b := (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hl')).dvd
  obtain ⟨t,rfl⟩ : _ ∣ t := (isUnit_iff_ne_zero.mpr (pow_ne_zero 3 hl')).dvd
  have ht' := right_ne_zero_of_mul ht
  obtain ⟨q,rfl⟩ : _ ∣ e := (isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero 5 hl') ht')).dvd
  rw [show -l*(l^3*t) = -(l^4)*t by ring] at h
  obtain ⟨h₀,_⟩ := Angle.normalize h hl' ht'
  obtain ⟨rfl,hq,_⟩ := h₀.labels ht'
  intro he
  have he' : q+a-1 = 0 := by
    apply mul_left_cancel₀ (show 16*l^8 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ hl'))
    linear_combination he
  have hq' : q = -7/3 := by linear_combination h₀.nine/3-he'
  norm_num [hq'] at hq

end J2.Octuple
