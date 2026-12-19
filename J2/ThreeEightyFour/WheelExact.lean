module

public import J2.ThreeEightyFour.WheelStage
public import J2.Residue.FirstQuotient

/-! # Rigidity of the first coefficient of the quotient on the 5/4 chart -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Wheel
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

def quartic (a : K) : K[X] := X^4-C a

omit [CharZero K] [IsAlgClosed K] in
theorem quartic_ne (a : K) : quartic a ≠ 0 :=
  (monic_X_pow_sub_C a (by decide : 4 ≠ 0)).ne_zero

omit [CharZero K] [IsAlgClosed K] in
theorem quartic_degree (a : K) : (quartic a).natDegree = 4 := natDegree_X_pow_sub_C

theorem constant (ha : a ≠ 0) (h : ExactDerivative (C b) (X^9*quartic a^4)) : b = 0 := by
  by_contra hn
  have hx := X_ne_zero (R := K)
  have hg := quartic_ne a
  have hd := mul_ne_zero (pow_ne_zero 9 hx) (pow_ne_zero 4 hg)
  have hh := mul_ne_zero (pow_ne_zero 8 hx) (pow_ne_zero 3 hg)
  have ht : ∀ t : K, (X^9*quartic a^4).rootMultiplicity t ≤ (C b).rootMultiplicity t+1+
      (X^8*quartic a^3).rootMultiplicity t := by
    intro t
    rw [rootMultiplicity_mul hd,rootMultiplicity_mul hh,order_pow hx,order_pow hx,
      order_pow hg,order_pow hg]
    by_cases h₀ : t = 0
    · have h₁ : (quartic a).rootMultiplicity t = 0 :=
        rootMultiplicity_eq_zero (by simp [IsRoot,quartic,h₀,ha])
      have h₂ := order_le_degree (X : K[X]) t
      rw [natDegree_X] at h₂
      omega
    have h₁ : (X : K[X]).rootMultiplicity t = 0 :=
      rootMultiplicity_eq_zero (by simpa [IsRoot] using h₀)
    have h₂ := rootMultiplicity_le_one_of_separable
      (show (quartic a).Separable from separable_X_pow_sub_C a (by norm_num) ha) t
    omega
  have he := h.degree (C_ne_zero.mpr hn) hh ht
  rw [natDegree_mul (pow_ne_zero 9 hx) (pow_ne_zero 4 hg),
    natDegree_mul (pow_ne_zero 8 hx) (pow_ne_zero 3 hg),natDegree_pow,natDegree_pow,
    natDegree_pow,natDegree_pow,natDegree_C,natDegree_X,quartic_degree] at he
  omega

theorem midpoint {s u : K} (ha : a ≠ 0)
    (h : ExactDerivative (C s+C u*X^4) (X^9*quartic a^4)) : 5*s+2*u*a = 0 := by
  have hex : ExactDerivative (8*C a-20*X^4) (X^9*quartic a^4) := by
    refine ⟨1,X^8*quartic a^3,mul_ne_zero (pow_ne_zero _ X_ne_zero)
      (pow_ne_zero _ (quartic_ne _)),?_⟩
    rw [derivative_one,derivative_mul,derivative_X_pow,derivative_pow]
    simp only [quartic,map_sub,derivative_X_pow,derivative_C]
    norm_num [map_ofNat]
    ring
  apply constant ha
  exact h.linear hex 5 (C u*C ((4:K)⁻¹)) (by simp)
    (by simp [derivative_mul]) (by
      rw [← map_mul,map_add,map_mul,map_mul,map_mul,map_ofNat,map_ofNat]
      have hh : C ((4:K)⁻¹)*4 = 1 := by
        rw [← map_ofNat (C : K →+* K[X]),← map_mul,inv_mul_cancel₀ (by norm_num),map_one]
      rw [map_mul]
      linear_combination -(2*C a-5*X^4)*C u*hh)

theorem Stage.midpoint {s u : K} (h : Stage P Q f L J) (ha : a ≠ 0)
    (hf : f = X^6*quartic a^3)
    (hp : coeffX P 1 = X^15*quartic a^8*(C s+C u*X^4))
    (hq : 3*coeffX Q 1 = 4*f*coeffX P 1) : 5*s+2*u*a = 0 := by
  have ht := exact_first_quotient (by decide) h.equation h.jn
    (by rw [h.second]; exact pow_ne_zero _ h.monic.ne_zero)
  rw [h.first,h.second] at ht
  have hh : ExactDerivative (-(3:K[X])*(coeffX P 1*f^4-f^3*coeffX Q 1)) ((f^4)^2) :=
    ht.linear ht (-3) 0 (by simp) (by simp) (by ring)
  apply Wheel.midpoint ha
  refine hh.cross (pow_ne_zero _ (pow_ne_zero _ h.monic.ne_zero)) ?_
  have he : coeffX P 1*(X^9*quartic a^4) = (C s+C u*X^4)*f^4 := by rw [hp,hf];ring
  linear_combination f^3*(X^9*quartic a^4)*hq + f^4*he

end J2.ThreeEightyFour.Wheel
