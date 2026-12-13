module

public import J2.GD.Positive.Theta

/-! # Reversing a weighted bracket and removing the common spacing -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.GD

variable {K : Type*} [Field K] {p q f g : Polynomial K} {a c : K} {m n i j b : ℕ}

theorem reflect_radial (hp : p.natDegree ≤ i) :
    reflect i (radial p) = i*reflect i p-radial (reflect i p) := by
  ext k
  rw [coeff_sub,coeff_natCast_mul,radial_coeff,coeff_reflect,radial_coeff,coeff_reflect]
  rcases le_or_gt k i with hk|hk
  · rw [revAt_le hk,Nat.cast_sub hk]
    ring
  · rw [revAt_eq_self_of_lt hk,coeff_eq_zero_of_natDegree_lt (hp.trans_lt hk)]
    ring

theorem reflect_theta (hp : p.natDegree ≤ i) (hq : q.natDegree ≤ j)
    (he : m*i = n*j) :
    reflect (i+j) (theta m n p q) = -theta m n (reflect i p) (reflect j q) := by
  rw [theta,reflect_sub,← map_natCast C,← map_natCast C,reflect_C_mul,reflect_C_mul,
    reflect_mul _ _ ((radial_le _).trans hp) hq,reflect_mul _ _ hp ((radial_le _).trans hq),
    reflect_radial hp,reflect_radial hq,map_natCast,map_natCast,theta]
  have h : (m:Polynomial K)*i = n*j := by rw [← Nat.cast_mul,← Nat.cast_mul,he]
  linear_combination reflect i p * reflect j q * h

theorem radial_expand (b : ℕ) (f : Polynomial K) :
    radial (expand K b f) = b*expand K b (radial f) := by
  rw [radial,radial,expand_eq_comp_X_pow,derivative_comp,
    expand_eq_comp_X_pow,mul_comp,X_comp]
  have h := scaled_derivative_pow (X:Polynomial K) b
  rw [derivative_X,mul_one] at h
  linear_combination (derivative f).comp (X^b)*h

theorem theta_expanded (m n b : ℕ) (a c : K) (f g : Polynomial K) :
    theta m n (C a*expand K b f) (C c*expand K b g) =
      C (a*c*b)*expand K b (theta m n f g) := by
  have hr (d : K) (p : Polynomial K) : radial (C d*p) = C d*radial p := by
    rw [radial,radial,derivative_C_mul]; ring
  simp only [theta,hr,radial_expand,map_sub,map_mul,map_natCast]
  ring

structure Reflected (b i : ℕ) (p : Polynomial K) (a : K) (f : Polynomial K) : Prop where
  base : f.coeff 0 = 1
  low : f.natDegree*b ≤ i
  eqn : reflect i p = C a*expand K b f

theorem reflected (hb : 0 < b) (hp : p.natDegree ≤ i) (ha : a ≠ 0) (ht : p.coeff i = a)
    (hgap : ∀ k ≤ i, ¬ b ∣ i-k → p.coeff k = 0) :
    ∃ f, Reflected b i p a f := by
  let t := reflect i p
  let f := C a⁻¹ * contract b t
  have hle : t.natDegree ≤ i := natDegree_reflect_le.trans (max_le le_rfl hp)
  have he : t = C a*expand K b f := by
    rw [show f = C a⁻¹ * contract b t from rfl,map_mul,expand_C,← mul_assoc,← map_mul,
      mul_inv_cancel₀ ha,map_one,one_mul]
    ext k
    rw [coeff_expand hb]
    split
    · rename_i hk; rw [coeff_contract hb.ne',Nat.div_mul_cancel hk]
    rename_i hk
    rcases le_or_gt k i with hl|hl
    · rw [show t = reflect i p from rfl,coeff_reflect,revAt_le hl]
      exact hgap _ (by omega) (by rwa [Nat.sub_sub_self hl])
    · exact coeff_eq_zero_of_natDegree_lt (hle.trans_lt hl)
  refine ⟨f,?_,?_,he⟩
  · rw [show f = C a⁻¹ * contract b t from rfl,coeff_C_mul,coeff_contract hb.ne',
      zero_mul,coeff_reflect,revAt_le (Nat.zero_le _),Nat.sub_zero,ht,inv_mul_cancel₀ ha]
  · rwa [he,natDegree_C_mul ha,natDegree_expand] at hle

theorem Reflected.bracket [CharZero K] {L : K} {s : ℕ}
    (hf : Reflected b i p a f) (hg : Reflected b j q c g)
    (ha : a ≠ 0) (hc : c ≠ 0) (hb : 0 < b) (hp : p.natDegree ≤ i) (hq : q.natDegree ≤ j)
    (hbal : m*i = n*j) (he : b*s+1 = i+j)
    (h : (n:Polynomial K)*p*derivative q-m*derivative p*q = C L) :
    theta m n f g = C (L/(a*c*b))*X^s := by
  have hu := mul_ne_zero (mul_ne_zero ha hc) (Nat.cast_ne_zero.mpr hb.ne')
  have hh := reflect_theta hp hq hbal
  have hn : theta m n p q = -(C L*X^1) := by
    rw [theta_eq]
    linear_combination -X*h
  rw [hn,reflect_neg,reflect_C_mul,reflect_monomial,neg_inj,hf.eqn,hg.eqn,theta_expanded,
    ← he,revAt_le (by omega),Nat.add_sub_cancel] at hh
  apply expand_injective hb
  apply mul_left_cancel₀ (C_ne_zero.mpr hu)
  rw [← hh,map_mul (expand K b),expand_C,map_pow (expand K b),expand_X,← pow_mul,← mul_assoc,← map_mul,
    mul_div_cancel₀ _ hu]

end J2.GD
