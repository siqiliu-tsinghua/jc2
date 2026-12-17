module

public import J2.TwinTwelve.Satellite
public import J2.OneTwentySix.Edge

/-! # Scaling the finite table and preserving the nonzero linear shift -/

@[expose] public section
noncomputable section
namespace J2.TwinTwelve
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {a b c d t u v z J L N : K}
    {p q l e i j : ℕ}

def rhs (J L N a b c : K) :=
  C J+C L*x K+C N*(x K*(x K^3*y K+C a+C b*x K+C c*x K^2)^2)

structure Scaled (p q l : ℕ) (P Q : Plane K) (J L N a b c : K) : Prop where
  left : TableEnd p q l 2 P
  right : TableEnd p q l 3 Q
  mid : entry P q (8-p) = 0 ∨ entry P q (8-p) = -2
  nn : N ≠ 0
  bn : b ≠ 0
  jn : J ≠ 0
  source_eq : jac P Q = rhs J L N a b c

theorem TableEnd.dilate (h : TableEnd p q l e P) (hz : z ≠ 0) :
    TableEnd p q l e (J2.dilate z 1 1 P) := by
  refine ⟨⟨h.monic.bound.dilate _ _ _,?_⟩,h.right.dilate _ _ _,h.upper.dilate _ _ _,
    by simp [entry_dilate,hz,h.corner]⟩
  ext i
  rw [slice_coeff,entry_dilate,← slice_coeff,h.monic.top,Polynomial.coeff_one]
  split
  · next hi => simp [hi]
  simp

theorem scaled_source (h : jac P Q = C J*source a t u c d) (hz : z ≠ 0) :
    jac (dilate z 1 1 P) (dilate z 1 1 Q) =
      rhs (J*z) (J*z^2*OneForty.β a u) (J*(a^2)⁻¹*z^8)
        ((z^3)⁻¹*(-t)) ((z^3)⁻¹*(c*z)) ((z^3)⁻¹*(d*z^2)) := by
  have he : subst (C z*x K) (y K) (word t c d) =
      (C z)^3*(x K^3*y K+C ((z^3)⁻¹*(-t))+C ((z^3)⁻¹*(c*z))*x K+
        C ((z^3)⁻¹*(d*z^2))*x K^2) := by
    simp only [word,map_add,map_sub,map_mul,map_pow,subst_C,subst_x,subst_y,map_neg]
    have hn : C z^3*C (z^3)⁻¹ = (1:Plane K) := by
      rw [← map_pow,← map_mul,mul_inv_cancel₀ (pow_ne_zero 3 hz),map_one]
    linear_combination (C t-C c*C z*x K-C d*C z^2*x K^2)*hn
  simp only [dilate,map_one,one_mul,jac_subst,h,source,map_mul,map_add,subst_C,
    subst_x,map_pow,he,jac_C_mul_left,jac_x]
  simp only [y,pderiv_X_self]
  simp only [rhs,map_mul,map_pow,y]
  ring

theorem prepare_scale [CharZero K] [IsAlgClosed K] (a : K) (hq : 0 < q) :
    ∃ z : K, z ≠ 0 ∧ (z^q*a = 0 ∨ z^q*a = -2) := by
  by_cases ha : a = 0
  · exact ⟨1,one_ne_zero,.inl (by simp [ha])⟩
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-2/a) hq
  refine ⟨z,?_,.inr (by rw [hz,div_mul_cancel₀ _ ha])⟩
  intro he
  rw [he,zero_pow hq.ne'] at hz
  exact div_ne_zero (by norm_num) ha hz.symm

theorem OrbitTable.scaled [CharZero K] [IsAlgClosed K]
    (h : OrbitTable p q l P Q a t u c d J) (hq : 0 < q) :
    ∃ P Q : Plane K, ∃ J L N a b c, Scaled p q l P Q J L N a b c := by
  obtain ⟨z,hz,he⟩ := prepare_scale (entry P q (8-p)) hq
  exact ⟨_,_,_,_,_,_,_,_,h.left.dilate hz,h.right.dilate hz,
    by simpa only [entry_dilate,one_pow,mul_one,one_mul] using he,
    by simp [h.jn,h.an,hz],by simp [h.cn,hz],mul_ne_zero h.jn hz,scaled_source h.source_eq hz⟩

end J2.TwinTwelve
