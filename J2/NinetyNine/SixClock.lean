module

public import J2.NinetyNine.SixSquare

/-! # A square cannot account for the last row of the six-root clock -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.NinetyNine.Six

variable {K : Type*} [Field K] [CharZero K] {P Q Z : Plane K} {f W U A D : Polynomial K}
  {J : K}

omit [CharZero K] in
theorem Frame.last {N : ℕ} (h : Frame N P Q f J) (hz : Q^2-P^3 = x K^N*Z)
    (hw : 4*border Z = f^2*W) :
    3*f*derivative W-(12-(N:Polynomial K))*W*derivative f = C (4*J) := by
  have ht := congrArg border (h.defect le_rfl hz)
  norm_num only [Nat.cast_ofNat,Nat.sub_self,pow_zero,mul_one,
    border_localJac,h.first,map_mul border,h.second,border_C] at ht
  have hd := congrArg derivative hw
  rw [derivative_mul,derivative_mul,derivative_pow] at hd
  rw [derivative_pow] at ht
  norm_num [map_ofNat] at hd ht ⊢
  apply mul_left_cancel₀ (pow_ne_zero 3 h.sep.ne_zero)
  linear_combination 2*ht - 3*f^2*hd + (18-(N:Polynomial K))*f*derivative f*hw

theorem degree_four (hf : f ≠ 0) (hd : f.natDegree = 6) (hj : J ≠ 0)
    (he : 3*f*derivative W-2*W*derivative f = C (4*J)) : W.natDegree = 4 := by
  have h : Clock 5 3 f (f*W) (-(4*J)) := by
    refine ⟨by decide,by decide,hf,neg_ne_zero.mpr (mul_ne_zero (by norm_num) hj),?_⟩
    rw [derivative_mul,map_neg]
    rw [map_mul] at he
    norm_num
    linear_combination -f*he
  have ht := natDegree_mul hf (right_ne_zero_of_mul h.nonzero)
  rw [hd] at ht
  have := h.degree (by omega) (by omega)
  omega

theorem impossible (hf : f ≠ 0) (hd : f.natDegree = 6) (hj : J ≠ 0)
    (he : 3*f*derivative W-2*W*derivative f = C (4*J))
    (hdv : f ∣ W+12*D^2) (hl : D.natDegree ≤ 2) : False := by
  have hW := degree_four hf hd hj he
  have h₁ : W+12*D^2 = 0 := by
    by_contra hn
    have ht := natDegree_le_of_dvd hdv hn
    have ht' := natDegree_add_le W (12*D^2)
    have h₀ : (12*D^2).natDegree ≤ 4 := by
      rw [← map_ofNat (C : K →+* K[X]) 12,natDegree_C_mul (by norm_num),natDegree_pow]
      omega
    omega
  have h₂ : W = -(12*D^2) := eq_neg_of_add_eq_zero_left h₁
  have h₃ : D ∣ C (4*J) := by
    rw [← he,h₂,map_neg,derivative_mul,derivative_pow]
    refine ⟨-(3*f*(derivative 12*D+12*(2*derivative D)))+24*D*derivative f,?_⟩
    norm_num [map_ofNat]; ring
  have h₄ := natDegree_le_of_dvd h₃ (C_ne_zero.mpr (mul_ne_zero (by norm_num) hj))
  rw [natDegree_C] at h₄
  rw [h₂,natDegree_neg,← map_ofNat (C : K →+* K[X]) 12,
    natDegree_C_mul (by norm_num),natDegree_pow] at hW
  omega

theorem Frame.output [IsAlgClosed K] (h : Frame 10 P Q f J) :
    ∃ L T : Plane K, ∃ A W U : Polynomial K,
      Q-P*L = x K^5*T ∧ 2*border T = f*A ∧ W = 4*f*U-3*A^2 ∧
      3*f*derivative W-2*W*derivative f = C (4*J) := by
  obtain ⟨P',Q',Z,L,h',hz,⟨D,hD⟩,⟨V,hV⟩⟩ := h.normalize
  obtain ⟨S,B,hs,hb⟩ := Double.lift h'.square hz (by decide : 1 ≤ 5) le_rfl
  obtain ⟨T,ht,ht',U,hU⟩ := Double.second (Z := Z) h'.square (by decide) hs hb (by rw [hz,← pow_mul])
  refine ⟨L+S,T+x K*(V-D*S),border B,_,U,?_,?_,rfl,by
    have he := h'.last hz hU
    norm_num only [Nat.cast_ofNat] at he
    linear_combination he⟩
  · linear_combination hV - S*hD + ht
  · rw [map_add,map_mul,border_x,zero_mul,add_zero]; exact ht'

end J2.NinetyNine.Six
