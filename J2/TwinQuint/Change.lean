module

public import J2.TwinQuint.Frame
public import J2.IntegralAxis.Translate

/-! # Affine changes of the variable in the two response equations -/

@[expose] public section
noncomputable section
namespace J2.TwinQuint
open Polynomial Residue IntegralAxis IntegralTwo

variable {K : Type*} [Field K] [CharZero K] {P Q H₀ : Plane K}
    {A B F G H I N U V T W R S L M : K[X]} {a b c d e u s v w j h z J : K} {i n m : ℕ}

local notation "D" => derivative
variable {g r t : K}

omit [CharZero K] in
theorem change_response (φ : K[X] →+* K[X]) (hd : ∀ A, φ (D A) = C r*D (φ A))
    (A U R : K[X]) :
    φ (response A U R) = response (φ A) (φ U) (C r*φ R) := by
  simp only [response,br,map_sub,map_mul,map_natCast,map_ofNat,hd,derivative_C_mul]
  ring

omit [CharZero K] in
theorem change_width (φ : K[X] →+* K[X]) (hd : ∀ A, φ (D A) = C r*D (φ A))
    (A T W : K[X]) :
    φ (width A T W) = width (φ A) (C r*φ T) (φ W) := by
  simp only [width,map_add,map_sub,map_mul,map_ofNat,map_pow,hd,derivative_C_mul]
  ring

omit [CharZero K] in
theorem change_constraint (φ : K[X] →+* K[X]) (hd : ∀ A, φ (D A) = C r*D (φ A))
    (h : constraint A T W V S) :
    constraint (φ A) (C r*φ T) (φ W) (φ V) (C r*φ S) := by
  unfold constraint at h ⊢
  have hh := congrArg φ h
  simp only [br,map_sub,map_mul,map_ofNat,map_natCast,map_pow,map_neg,hd,
    derivative_C_mul] at hh ⊢
  linear_combination hh

omit [CharZero K] in
theorem change_angle (φ : K[X] →+* K[X]) (hd : ∀ A, φ (D A) = C r*D (φ A))
    (hc : ∀ x, φ (C x) = C x) (he : v*r = 1) (h : br 2 5 A B = C j) :
    br 2 5 (φ A) (φ B) = C (v*j) := by
  have hh := congrArg φ h
  have h₀ : C v*C r = 1 := by rw [← map_mul,he,map_one]
  rw [map_mul,← hc j,← hh]
  simp only [br,map_sub,map_mul,map_natCast,hd]
  linear_combination -((↑(2:ℕ) : K[X])*φ A*D (φ B)-↑(5:ℕ)*D (φ A)*φ B)*h₀

omit [CharZero K] in
theorem variable_change (hv : v ≠ 0) (he : v*r = 1) (t : K) :
    ∃ φ : K[X] →+* K[X], (∀ A, φ (D A) = C r*D (φ A)) ∧
      (∀ A, (φ A).natDegree = A.natDegree) ∧ (∀ x, φ (C x) = C x) ∧
      φ X = affine v t ∧ (∀ A, (φ A).coeff 1 = (taylor t A).coeff 1*v) := by
  refine ⟨compRingHom (affine v t),?_,?_,fun _ => C_comp,X_comp,?_⟩
  · intro A
    change (D A).comp _ = C r*D (A.comp _)
    have h₁ : D (affine v t) = C v := by simp [affine]
    rw [derivative_comp,h₁,← mul_assoc,← map_mul,mul_comm r,he,map_one,one_mul]
  · intro A
    change (A.comp _).natDegree = _
    have ht : (affine v t).natDegree = 1 := by
      unfold affine
      rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C_mul_X _ hv,natDegree_C];decide),
        natDegree_C_mul_X _ hv]
    rw [natDegree_comp,ht,mul_one]
  intro A
  change (A.comp (affine v t)).coeff 1 = _
  have hh : A.comp (affine v t) = (taylor t A).comp (C v*X) := by
    rw [taylor_apply,comp_assoc,add_comp,X_comp,C_comp];rfl
  rw [hh,comp_C_mul_X_coeff,pow_one]

theorem Frame.standard (h : Frame A B R S s u w g j) :
    ∃ (A B R S : K[X]) (u g j : K), Frame A B R S s u (-1) g j ∧ R.coeff 1 = 0 := by
  obtain ⟨t,ht⟩ := kill_next (n := 1) h.degR
  let v := -w⁻¹
  have hv : v ≠ 0 := neg_ne_zero.mpr (inv_ne_zero h.wn)
  have hw := neg_ne_zero.mpr h.wn
  have he : v*(-w) = 1 := by rw [show v = -w⁻¹ from rfl,neg_mul_neg,inv_mul_cancel₀ h.wn]
  obtain ⟨φ,hd,hn,hc,hX,h₁⟩ := variable_change hv he t
  let u' := -w*(s*t+u)
  let g' := g+3*w*t
  have hwv : w*v = -1 := by linear_combination -he
  have ht' : C (-w)*φ (affine s u) = affine s u' := by
    simp only [affine,map_add,map_mul,hX,hc,u',map_neg]
    have eq : C w*C v = -1 := by rw [← map_mul,hwv,map_neg,map_one]
    linear_combination -C s*X*eq
  have hu : φ (affine (3*w) g) = affine (3*(-1)) g' := by
    rw [affine,map_add,map_mul,hc,hc,hX,affine,affine,← hwv]
    simp only [map_mul,g',map_add]
    ring
  have hh : φ (affine (-4*s*w) (stage s u w g)) = affine (-4*s*(-1)) (stage s u' (-1) g') := by
    have h₀ : stage s u' (-1) g' = stage s u w g+(-4*s*w)*t := by
      unfold stage u' g'
      ring
    rw [affine,map_add,map_mul,hc,hc,hX,affine,affine,h₀,← hwv]
    simp only [map_mul,map_add]
    ring
  refine ⟨φ A,φ B,C (-w)*φ R,C (-w)*φ S,u',g',v*j,⟨(hn A).trans h.degA,(hn B).trans h.degB,
    mul_ne_zero hv h.jn,neg_ne_zero.mpr one_ne_zero,change_angle φ hd hc he h.angle,?_,?_,?_,?_⟩,?_⟩
  · exact (natDegree_C_mul hw).trans ((hn R).trans h.degR)
  · exact (natDegree_C_mul hw).trans_le ((hn S).trans_le h.degS)
  · have e := h.bound
    rw [← hn,change_width φ hd,change_response φ hd,hu,ht'] at e
    exact e
  · have e := change_constraint φ hd h.third
    rwa [change_response φ hd,hu,ht',hh] at e
  rw [coeff_C_mul,h₁,ht,zero_mul,mul_zero]

omit [CharZero K] in
theorem Frame.rescale (h : Frame A B R S s u w g j) (ha : a ≠ 0) (hb : b ≠ 0) :
    Frame (C a*A) (C b*B) R S s u w g (a*b*j) := by
  have he : response (C a*A) (affine (3*w) g) R =
      C a*response A (affine (3*w) g) R := by
    simp only [response,br,derivative_C_mul];ring
  refine ⟨by rw [natDegree_C_mul ha,h.degA],by rw [natDegree_C_mul hb,h.degB],
    mul_ne_zero (mul_ne_zero ha hb) h.jn,h.wn,?_,h.degR,h.degS,?_,?_⟩
  · rw [map_mul,map_mul,← h.angle]
    simp only [br,derivative_C_mul];ring
  · rw [he]
    apply le_trans _ ((natDegree_C_mul_le (a^2) _).trans h.bound)
    refine le_of_eq (congrArg natDegree ?_)
    simp only [TwinQuint.width,derivative_C_mul,map_pow];ring
  rw [he]
  have hh := h.third
  simp only [constraint,br,derivative_C_mul] at hh ⊢
  linear_combination C a*hh

theorem Frame.normal (h : Frame A B R S s u w g j) :
    ∃ (A B R S : K[X]) (u g j : K), Frame A B R S s u (-1) g j ∧
      R.coeff 1 = 0 ∧ A.Monic ∧ B.Monic := by
  obtain ⟨A,B,R,S,u,g,j,h,hr⟩ := h.standard
  have ha : A ≠ 0 := ne_zero_of_natDegree_gt (show 0 < A.natDegree by rw [h.degA];decide)
  have hb : B ≠ 0 := ne_zero_of_natDegree_gt (show 0 < B.natDegree by rw [h.degB];decide)
  exact ⟨_,_,_,_,_,_,_,h.rescale (inv_ne_zero (leadingCoeff_ne_zero.mpr ha))
    (inv_ne_zero (leadingCoeff_ne_zero.mpr hb)),hr,by rw [mul_comm]; exact monic_mul_leadingCoeff_inv ha,
    by rw [mul_comm];exact monic_mul_leadingCoeff_inv hb⟩

end J2.TwinQuint
