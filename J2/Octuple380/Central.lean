module

public import J2.IntegralThree.Model
public import J2.TwoRoots.Original

/-! # The central face of the octuple orbit at degree 380 -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Residue Poles
open scoped Classical

open IntegralAxis TwoRoots IntegralThree MvPolynomial
variable {K : Type*} [Field K] {P Q H U V F G T W S : Plane K}
    {f g A B R : Polynomial K} {z a b c d u v w J : K} {i j m n k e l : ℕ}

abbrev Input (P Q H : Plane K) (z : K) := Branch P Q H z 76 3 5 57 19 7 2 19 5 8

theorem corner (h : Input P Q H z) : idx 3 9 ∈ P.support := by
  have h₀ : (col H).natTrailingDegree = 3 := by
    rw [← row_order_zero]
    have := h.col_zero
    omega
  obtain ⟨α,_,hα,_,he,_⟩ := h.powers
  have ht : Top (-axis 1) H (-3) := by
    simpa [h₀] using profile_bottom h.homogeneous (by decide : (1:Fin 2) ≠ 0)
      (by norm_num) h.base_ne
  have hb := (ht.pow 3).C_mul hα
  rw [← he] at hb
  obtain ⟨d,hd,hw⟩ := hb.realized
  obtain ⟨hd,he'⟩ := mem_face_iff.mp hd
  rw [wt_neg,wt_axis] at hw
  rw [wt_mixed] at he'
  rwa [show d = idx 3 9 by apply exp_ext <;> simp only [idx_left,idx_right] <;> omega] at hd

variable [CharZero K] [IsAlgClosed K]

theorem sides (h : Input P Q H z) : Top (mixed 1 2) P 3 ∧ Top (mixed 1 2) Q 5 ∧
    CommonPower (mixed 1 2) 1 (face (mixed 1 2) 3 P) (face (mixed 1 2) 5 Q) 3 5 := by
  obtain ⟨t,_,h₁,_⟩ := h.minimal.common h.degrees (by decide : 0 < mixed 1 1 1)
  obtain ⟨d,hd,ht⟩ := h₁.realized
  have hp := corner h
  have hm := h₁.bound _ hp
  have hn := h.leading_left.bound _ hd
  rw [wt_mixed] at ht hn
  rw [wt_mixed,idx_left,idx_right] at hm
  have ht' : t = 2 := by omega
  obtain ⟨s,hs,ha,hb,hc⟩ := h.minimal.common h.degrees (by decide : 0 < mixed 1 2 1)
  obtain ⟨p,hh,hw⟩ := ha.realized
  have hv := h₁.bound _ hh
  rw [wt_mixed] at hv hw
  have hs' : s = 1 := by
    by_contra he
    apply h.minimal.keller.no_diagonal h₁ (by omega)
    refine ⟨_,mem_face_iff.mpr ⟨hp,by rw [wt_mixed,idx_left,idx_right]; omega⟩,
      _,mem_face_iff.mpr ⟨hh,by rw [wt_mixed]; omega⟩,?_⟩
    intro he'
    have := congrArg (fun d : Exponent => d 0) he'
    simp only [idx_left] at this
    omega
  subst s
  simpa using And.intro ha (And.intro hb hc)

theorem central (h : Input P Q H z) :
    ∃ p q r : K, p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧
      col (face (mixed 1 2) 3 P) = Polynomial.C p *
        (Polynomial.C q * Polynomial.X^3 + Polynomial.C r * Polynomial.X)^3 := by
  obtain ⟨ha,_,T,p,b,ht,hw,hp,_,he,_⟩ := sides h
  have hd : (col T).natDegree ≤ 3 := by
    obtain ⟨v,hv,hv'⟩ := ((profile_top hw (by decide : (1:Fin 2) ≠ 0)
      (by decide) ht).pow 3 |>.C_mul hp).realized
    rw [← he] at hv
    obtain ⟨hv,ht'⟩ := mem_face_iff.mp hv
    have hh := h.leading_left.bound _ hv
    rw [wt_axis] at hv'
    rw [wt_mixed] at hh ht'
    unfold col
    omega
  have eq : col T = Polynomial.C ((col T).coeff 3) * Polynomial.X^3 +
      Polynomial.C ((col T).coeff 1) * Polynomial.X := by
    ext i
    have hz (hi : i ≠ 1) (hi' : i ≠ 3) : (col T).coeff i = 0 := by
      by_contra hn
      obtain ⟨m,hm,hm'⟩ := profile_hit hn
      have hv : wt (mixed 1 2) m = 1 := hw (mem_support_iff.mp hm)
      rw [wt_mixed] at hv
      have := (Polynomial.le_natDegree_of_ne_zero hn).trans hd
      omega
    by_cases h₁ : i = 1
    · simp [h₁]
    by_cases h₃ : i = 3
    · simp [h₃]
    rw [hz h₁ h₃,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul,
      Polynomial.coeff_X,ite_eq_right (Ne.symm h₁),ite_eq_right h₃]
    ring
  have hh := congrArg col he
  rw [map_mul,col_C,map_pow,eq] at hh
  have hn (i j : ℕ) (hij : j = 3+2*i) (h₀ : idx i j ∈ P.support) :
      (col (face (mixed 1 2) 3 P)).coeff j ≠ 0 := by
    simpa only [idx_right] using profile_mem (homogeneous_face (mixed 1 2) 3 P)
      (by decide : (1:Fin 2) ≠ 0) (by decide)
      (mem_face_iff.mpr ⟨h₀,by rw [wt_mixed,idx_left,idx_right]; omega⟩)
  refine ⟨p,_,_,hp,?_,?_,hh⟩
  · intro hz
    have h₉ := hn 3 9 rfl (corner h)
    rw [hh,hz,map_zero,zero_mul,zero_add,mul_pow,← mul_assoc,← map_pow,← map_mul,
      Polynomial.coeff_C_mul_X_pow] at h₉
    simp at h₉
  obtain ⟨n,hp',hi⟩ := h.minimal.intercept h.degrees
  have hz := ha.bound _ hi
  rw [wt_mixed,idx_left,idx_right] at hz
  rw [show 3*n=3 by omega] at hi
  intro hv
  have h₃ := hn 0 3 rfl hi
  rw [hh,hv,map_zero,zero_mul,add_zero,mul_pow,← pow_mul,← mul_assoc,← map_pow,← map_mul,
    Polynomial.coeff_C_mul_X_pow] at h₃
  simp at h₃

end J2.Octuple380
