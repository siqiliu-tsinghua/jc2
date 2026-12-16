module

public import J2.AxisEight.Principal

/-! # Ordinary homogeneous layers at a finite point -/

@[expose] public section
noncomputable section
namespace J2.AxisEight
open Polynomial Residue IntegralAxis

variable {K : Type*} [Field K] {P Q U V W Z T : Plane K} {J j k z a u v w c e : K}
    {A B F G H I M N D E R L p q f g h b d r s t : K[X]} {i l m n : ℕ}

/-- All terms have total degree at least m. -/
def Floor (P : Plane K) (m : ℕ) : Prop := Bound (inward 1 1) P (-(m:ℤ))

/-- Evaluate the homogeneous part of total degree m at the first variable 1. -/
def form (P : Plane K) (m : ℕ) := coeffX (zoom 1 1 P) m

theorem form_coeff {j : ℕ} (P : Plane K) (he : i+j = m) :
    (form P m).coeff j = (coeffX P i).coeff j := by
  rw [form,coeffX_coeff,coeffX_coeff,← he]
  simpa only [one_mul] using entry_zoom 1 (by decide : 0 < 1) P i j

theorem form_degree (P : Plane K) (m : ℕ) : (form P m).natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [form,coeffX_coeff,← slice_coeff,slice_zoom,one_mul]
  exact X_pow_dvd_iff.mp (dvd_mul_right _ _) _ hj

theorem form_eval (h : Bound (axis 0) P 4) : (form P 5).eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero,form_coeff P (show 5+0 = 5 from rfl),
    h.coeffX_zero (by decide),coeff_zero]

theorem floor_of (h : ∀ i j, i+j < m → (coeffX P i).coeff j = 0) : Floor P m := by
  intro d hd
  rw [wt_inward,one_mul,one_mul,neg_le_neg_iff]
  by_contra! ht
  have he := h (d 0) (d 1) (by omega)
  rw [coeffX_coeff,entry,idx_eta] at he
  exact MvPolynomial.mem_support_iff.mp hd he

theorem Floor.grow (hp : Floor P m) (hz : form P m = 0) : Floor P (m+1) := by
  apply floor_of
  intro i j hij
  by_cases ht : i+j = m
  · rw [← form_coeff P ht,hz,coeff_zero]
  by_contra he
  rw [coeffX_coeff,entry] at he
  have hh := hp _ (MvPolynomial.mem_support_iff.mpr he)
  rw [wt_inward,idx_left,idx_right,one_mul,one_mul] at hh
  omega

theorem Floor.zoom (hp : Floor P m) :
    Residue.zoom 1 1 P = x K^m*reindex (inward 1 1) (-(m:ℤ)) 1 P := by
  simpa only [Nat.cast_one] using zoom_eq (m := m) (a := 1) (b := 1) (by
    simpa only [Floor,Nat.cast_one] using hp)

theorem pad_border (P : Plane K) (m : ℕ) : coeffX (x K^m*P) m = border P :=
  (coeffX_pad P m 0).trans (coeffX_zero P)

theorem Floor.border (hp : Floor P m) :
    form P m = J2.border (reindex (inward 1 1) (-(m:ℤ)) 1 P) := by
  rw [form,hp.zoom,pad_border]

theorem Floor.cut (hp : Floor P m) (hq : Floor Q n) (hc : form Q n = C c*(form P m)^i)
    (hi : m*i = n) : Floor (Q-MvPolynomial.C c*P^i) (n+1) := by
  have hm : Bound (inward 1 1) (P^i) (-(n:ℤ)) := by
    subst n
    simpa [mul_comm] using (show Bound (inward 1 1) P (-(m:ℤ)) from hp).pow i
  refine Floor.grow (Bound.sub hq (hm.C_mul c)) ?_
  rw [form,map_sub,map_mul,map_pow,hp.zoom,hq.zoom,mul_pow,← pow_mul,hi,
    show Residue.zoom 1 1 (MvPolynomial.C c) = MvPolynomial.C c from subst_C _ _ _,
    mul_left_comm (MvPolynomial.C c),coeffX_sub,pad_border,pad_border,map_mul,border_C,map_pow,
    ← hp.border,← hq.border,hc,sub_self]

theorem cut_jac (P Q : Plane K) (c : K) (i : ℕ) :
    jac P (Q-MvPolynomial.C c*P^i) = jac P Q := by
  rw [jac_sub_right,jac_C_mul_right,jac_pow_right,jac_self,mul_zero,mul_zero,sub_zero]

theorem Floor.source (hp : Floor P m) (hq : Floor Q n)
    (hj : jac P Q = MvPolynomial.C J*x K^6) (hl : m+n ≤ 8) :
    br m n (form P m) (form Q n) = if m+n = 8 then C J else 0 := by
  have he : localJac 0 0 P Q = MvPolynomial.C (-J)*x K^7 := by
    rw [show localJac 0 0 P Q = -(x K*jac P Q) by
      simp only [localJac,radial,jac,Int.cast_zero];ring,hj,map_neg]
    ring
  have ht := congrArg J2.border (inward_source (a := 1) (b := 1) hp hq he)
  simp only [border_localJac,map_mul,map_pow,border_C,border_x,Int.cast_one,one_mul,
    mul_zero,zero_add,Int.cast_neg,Int.cast_natCast,← hp.border,← hq.border] at ht
  unfold br
  split
  · rename_i hh
    rw [show (-↑m + -↑n + 1 + (↑(7:ℕ):ℤ)).toNat = 0 by omega,pow_zero,mul_one,map_neg] at ht
    linear_combination -ht
  rename_i hh
  rw [zero_pow (show (-↑m + -↑n + 1 + (↑(7:ℕ):ℤ)).toNat ≠ 0 by omega),mul_zero] at ht
  linear_combination -ht

end J2.AxisEight
