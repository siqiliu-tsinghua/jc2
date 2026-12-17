module

public import J2.SevenPair.Clear
public import J2.Moment.BoxQuotient
public import J2.Poles.SevenRegular

/-! # The sixth residue and the four low moments of the cubic root -/

@[expose] public section
noncomputable section
namespace J2.SevenPair
open Polynomial Residue Poles TwoTwentyEight

variable {K : Type*} [Field K] {P Q R H A B Z : Plane K} {f M T W : Polynomial K}
    {J a b z ε u v w : K} {i j k l n : ℕ}

open Moment

structure Regular (P Q : Plane K) (f : Polynomial K) (J : K) : Prop extends Pair P Q f J where
  leftCap : Bound (axis 0) P 9
  rightCap : Bound (axis 0) Q 15

theorem numerator (hd : (span K^n*f).natDegree ≤ 2*n+k) :
    f.natDegree ≤ k := by
  by_cases h : f = 0
  · simp [h]
  rw [natDegree_mul (span_monic.pow n).ne_zero h,natDegree_pow,span_degree] at hd
  omega

theorem low_terms (hd : f.natDegree ≤ 1) :
    f = C (f.coeff 0)+C (f.coeff 1)*X := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow' (show f.natDegree < 2 by omega)]
  simp [Finset.sum_range_succ]

theorem fifth_slope (hd : (span K^5*f).natDegree ≤ 11) :
    (span K^5*f).coeff 11 = f.eval 1-f.eval 0 := by
  have hh : (span K^5).natDegree = 10 := by rw [natDegree_pow,span_degree]
  have he := low_terms (numerator (k := 1) hd)
  have hx := (span_monic (K:=K) |>.pow 5).coeff_natDegree
  rw [hh] at hx
  have hn := coeff_eq_zero_of_natDegree_lt (show (span K^5).natDegree < 11 by omega)
  conv_lhs => rw [he]
  rw [mul_add,← mul_assoc,coeff_add,coeff_mul_C,hn,coeff_mul_X,coeff_mul_C,hx]
  conv => rhs; rw [he]
  simp

variable [CharZero K] [IsAlgClosed K]

theorem Clearance.pole (c : Clearance n P Q A B) (h : TwoEnds n P Q f J)
    (ht : Poly P Q (3*n) W) :
    W.coeff 6 = entry (center 1 B) 6 5+entry (center 0 B) 6 5 := by
  have hn := h.pos
  obtain ⟨S,U,m⟩ := model h.hp h.top (precision n)
  obtain ⟨V,L,hv,ha,hb⟩ := m.proper (k := 11) (by omega) both_monic (h.quietB m)
    c.divB ht (i := 6) (by decide) (by unfold precision; omega)
  obtain ⟨F,hF⟩ := both_dvd (k := 40) (fun _ _ e => (c.local_bounds h e).2)
    (i := 6) (l := 5) (by decide)
  have e₀ : EndPoint (0:K) (-1) := .inl ⟨rfl,rfl⟩
  have e₁ : EndPoint (1:K) 1 := .inr ⟨rfl,rfl⟩
  have hf : V = span K^5*(F-span K*coeffX L 6) := by
    rw [hb,coeffX_sub,hF,both,coeffX_vertical_mul,pow_succ (span K) 5,mul_sub,mul_assoc]
  rw [hf] at hv ha
  rw [← ha,fifth_slope hv,e₁.value hF,e₀.value hF]
  norm_num [span,sub_eq_add_neg]

theorem Regular.low (h : Regular P Q f J) (hj : j ≤ 3) :
    ∃ W, Poly Q (y K^j*P^2) 75 W ∧ W.coeff 4 = 0 := by
  have hp : Box P 9 45 := ⟨h.leftCap,h.hp⟩
  have hq : Box Q 15 75 := ⟨h.rightCap,h.hq⟩
  have hr : Box (P^2) 18 90 := by rw [pow_two]; exact hp.mul hp
  have hjac := (Data.seven_order (m := 15) hp hq h.equation).power 2
  have hb : Power (Moment.turn 15 75 Q) (Moment.turn 18 90 (P^2)) 75 90 1 := by
    rw [pow_two,show 18 = 9+9 by decide,show 90 = 45+45 by decide,hp.turn_mul hp,← pow_two]
    exact hjac
  obtain ⟨W,m,d⟩ := hq.moment hr h.other (by decide) (d := 3) rfl
    (j := j) (by omega) (by omega) hb
  exact ⟨_,m.poly_unit h.other,coeff_eq_zero_of_natDegree_lt (by omega)⟩

theorem Clearance.proper (c : Clearance n P Q A B) (h : TwoEnds n P Q f J)
    (hl : ∃ W, Poly Q (y K^j*P^2) (5*n) W ∧ W.coeff 4 = 0) :
    ∃ L : Polynomial K, (X^j*coeffX A 4-span K^6*L).natDegree ≤ 10 := by
  have hn := h.pos
  obtain ⟨S,U,m⟩ := model h.hq h.other (precision n)
  obtain ⟨W,hw,hz⟩ := hl
  have hq : Quiet S (along U*(both K*(y K^j*P^2))) (5*n) 6 := by
    intro L T ht i hi
    rw [show L*(along U*(both K*(y K^j*P^2))) = L*y K^j*(along U*(both K*P^2)) by ring] at ht ⊢
    exact h.quietA m (L*y K^j) T ht i hi
  have hd : x K^6 ∣ both K*(y K^j*P^2)-Q*(y K^j*A) := by
    rw [show both K*(y K^j*P^2)-Q*(y K^j*A) = y K^j*(both K*P^2-Q*A) by ring]
    exact dvd_mul_of_dvd_right c.divA _
  obtain ⟨V,L,hv,ha,hb⟩ := m.proper (k := 11) (by omega) both_monic hq hd hw
    (i := 4) (by decide) (by unfold precision; omega)
  rw [hz] at ha
  rw [coeffX_sub,both,coeffX_vertical_mul,← vertical_X,← map_pow,coeffX_vertical_mul] at hb
  refine ⟨coeffX L 4,?_⟩
  rw [← hb]
  by_contra hn
  have ht : V.natDegree = 11 := by omega
  apply leadingCoeff_ne_zero.mpr (show V ≠ 0 by rintro rfl; simp at ht)
  rw [← coeff_natDegree,ht,ha]

omit [CharZero K] [IsAlgClosed K] in
theorem lower_degree {L : Polynomial K}
    (h : (f-span K^6*L).natDegree ≤ 10)
    (hs : ∀ j ≤ 3, ∃ V : Polynomial K, (X^j*f-span K^6*V).natDegree ≤ 10) :
    (f-span K^6*L).natDegree ≤ 7 := by
  have hu (j : ℕ) (hj : j ≤ 3) : (X^j*(f-span K^6*L)).natDegree ≤ 10 := by
    induction j with
    | zero => simpa only [pow_zero,one_mul] using h
    | succ j ih =>
      obtain ⟨V,hv⟩ := hs _ hj
      have hd : (X^(j+1)*(f-span K^6*L)).natDegree ≤ 11 := by
        rw [pow_succ',mul_assoc]
        exact (natDegree_mul_le).trans (by rw [natDegree_X]; have := ih (by omega); omega)
      have he : X^(j+1)*(f-span K^6*L) = X^(j+1)*f-span K^6*V := by
        apply sub_eq_zero.mp
        apply eq_zero_of_dvd_of_natDegree_lt (show span K^6 ∣ _ from ⟨V-X^(j+1)*L,by ring⟩)
        rw [natDegree_pow,span_degree]
        exact lt_of_le_of_lt (natDegree_sub_le _ _) (by omega)
      rwa [he]
  by_cases hn : f-span K^6*L = 0
  · simp [hn]
  have hd := hu 3 le_rfl
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hn,natDegree_X_pow] at hd
  omega

theorem Cleared.affine (c : Cleared P Q A B) (h : Regular P Q f J) :
    ∃ F L : Polynomial K, F.natDegree ≤ 1 ∧ coeffX A 4 = span K^3*F + span K^6*L := by
  obtain ⟨L,hl⟩ := c.proper (j := 0) h.toTwoEnds (h.low (by decide))
  rw [pow_zero,one_mul] at hl
  have hd := lower_degree hl (fun _ hj => c.proper h.toTwoEnds (h.low hj))
  obtain ⟨F,hF⟩ := both_dvd (k := 26) (fun _ _ e => (c.local_bounds h.toTwoEnds e).1)
    (i := 4) (l := 3) (by decide)
  have he : coeffX A 4-span K^6*L = span K^3*(F-span K^3*L) := by rw [hF]; ring
  rw [he] at hd
  exact ⟨_,_,numerator (k := 1) hd,sub_eq_iff_eq_add.mp he⟩

end J2.SevenPair
