module

public import J2.TwoFiftyTwo.Twenty.Variation

/-! # Transport of the three leading amplitudes and the invariant angular condition -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Twenty
open Polynomial
open Residue hiding line
open TwoTwentyEight (line_entry)

variable {K : Type*} [Field K] {P Q U V R : Plane K} {E r : ℕ} {δ b z J B : K}
  {f L G : Polynomial K} {Z : Plane K} {i k : ℕ} {M : Polynomial K} {m n u w c d : K}

variable [CharZero K]

theorem Point.responses (h : Point P Q Z B δ J m n) (v : Movement P Q B u w c) :
    4*B*entry Z 5 5 = (9-14*(B*w))*entry Z 5 4-4*B*u*entry Z 4 6 ∧
    4*B*entry Z 6 3 = (9-22*(B*w))*entry Z 6 2-12*B*u*entry Z 5 4 ∧
    4*B*entry Z 7 1 = (9-30*(B*w))*entry Z 7 0-20*B*u*entry Z 6 2 := by
  have ht := v.transport h.degree h.high.1 h.adjusted
  have h1 := coeff_eq_zero_of_natDegree_lt
    (ht.trans_lt (by decide : 0 < 6))
  simp only [mul_assoc,add_mul,sub_mul,coeff_add,coeff_sub,coeff_ofNat_mul,coeff_C_mul,
    coeff_X_pow_mul',coeff_X_mul,coeff_X_pow,TwoTwentyEight.shift_coeff] at h1
  norm_num [TwoTwentyEight.shift_coeff,-coeffX_zero] at h1
  rw [line_entry (d := 14) h.z (i := 1) (j := 5) (k := 5) rfl,
    line_entry (d := 14) h.z (i := 0) (j := 4) (k := 5) rfl,
    line_entry (d := 14) h.z (i := 0) (j := 6) (k := 4) rfl] at h1
  have h2 := coeff_eq_zero_of_natDegree_lt
    (ht.trans_lt (by decide : 0 < 4))
  simp only [mul_assoc,add_mul,sub_mul,coeff_add,coeff_sub,coeff_ofNat_mul,coeff_C_mul,
    coeff_X_pow_mul',coeff_X_mul,coeff_X_pow,TwoTwentyEight.shift_coeff] at h2
  norm_num [TwoTwentyEight.shift_coeff,-coeffX_zero] at h2
  rw [line_entry (d := 14) h.z (i := 1) (j := 3) (k := 6) rfl,
    line_entry (d := 14) h.z (i := 0) (j := 2) (k := 6) rfl,
    line_entry (d := 14) h.z (i := 0) (j := 4) (k := 5) rfl] at h2
  have h3 := coeff_eq_zero_of_natDegree_lt
    (ht.trans_lt (by decide : 0 < 2))
  simp only [mul_assoc,add_mul,sub_mul,coeff_add,coeff_sub,coeff_ofNat_mul,coeff_C_mul,
    coeff_X_pow_mul',coeff_X_mul,coeff_X_pow,TwoTwentyEight.shift_coeff] at h3
  norm_num [TwoTwentyEight.shift_coeff,-coeffX_zero] at h3
  rw [line_entry (d := 14) h.z (i := 1) (j := 1) (k := 7) rfl,
    line_entry (d := 14) h.z (i := 0) (j := 0) (k := 7) rfl,
    line_entry (d := 14) h.z (i := 0) (j := 2) (k := 6) rfl] at h3
  refine ⟨?_,?_,?_⟩
  · linear_combination 2*B*h1+9*entry Z 5 4*mul_inv_cancel₀ h.bn
  · linear_combination 2*B*h2+9*entry Z 6 2*mul_inv_cancel₀ h.bn
  · linear_combination 2*B*h3+9*entry Z 7 0*mul_inv_cancel₀ h.bn

def obstruction (θ a p q : K) :=
  (10-44*θ)*(a*q-p^2)+(1-14*θ)*(a*p-a*q)

theorem Point.invariant (h : Point P Q Z B δ J m n) (v : Movement P Q B u w c) :
    (10-44*(B*w))*entry Z 4 6*(entry Z 5 4*entry Z 7 0-entry Z 6 2^2) +
      (1-14*(B*w))*entry Z 5 4*(entry Z 5 4*entry Z 6 2-entry Z 4 6*entry Z 7 0) = 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := h.responses v
  have he : (1-14*(B*w))*entry Z 5 4 = 4*B*u*entry Z 4 6 := by
    linear_combination 4*h.jets.first-h₁
  have hd : (10-44*(B*w))*(entry Z 5 4*entry Z 7 0-entry Z 6 2^2) +
      4*B*u*(entry Z 5 4*entry Z 6 2-entry Z 4 6*entry Z 7 0) = 0 := by
    linear_combination 4*h.jets.second-entry Z 5 4*h₃-entry Z 7 0*h₁+2*entry Z 6 2*h₂
  rw [he]
  linear_combination entry Z 4 6*hd

open Check
open TwoTwentyEight.Angular

structure Angle (θ a p q : K) : Prop where
  quintic : Horner.val a angleCoef = 0
  sixth : Horner.val a [754056]*p+Horner.val a l6Coef = 0
  seventh : Horner.val a [1508112]*q+Horner.val a l7Coef = 0
  condition : obstruction θ a p q = 0

theorem Point.angle (h : Point P Q Z B δ J m n) :
    ∃ θ a p q, (26*θ+1)*m = 4*B*n ∧ Angle θ a p q := by
  obtain ⟨u,w,c,v⟩ := h.moves
  obtain ⟨d,σ,hs⟩ := h.site.normalize
  have h₄ := hs.quotient 4 6 rfl
  have h₅ := hs.quotient 5 4 rfl
  have h₆ := hs.quotient 6 2 rfl
  have h₇ := hs.quotient 7 0 rfl
  rw [entry_face (by rw [wt_inward,idx_left,idx_right]; decide)] at h₄ h₅ h₆ h₇
  change entry Z 4 6 = m*d^4*value σ 257 at h₄
  change entry Z 5 4 = m*d^5*value σ 263 at h₅
  change entry Z 6 2 = m*d^6*value σ 269 at h₆
  change entry Z 7 0 = m*d^7*value σ 271 at h₇
  have hr := h.invariant v
  rw [h₄,h₅,h₆,h₇,← hs.same] at hr
  have hh := saturated hs.frame hs.same
  have ha := hh.identity angle_ok
  have hp := hh.identity l6_ok
  have hq := hh.identity l7_ok
  rw [Horner.encode_eval] at ha
  rw [Horner.linear_eval] at hp hq
  refine ⟨B*w,value σ 257,value σ 269,value σ 271,h.speed v,ha,hp,hq,?_⟩
  have hn : value σ 257 ≠ 0 := hs.frame.fourth
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 h.mn) (pow_ne_zero 16 hs.dn)) hn)
  unfold obstruction
  linear_combination hr

end J2.TwoFiftyTwo.Twenty
