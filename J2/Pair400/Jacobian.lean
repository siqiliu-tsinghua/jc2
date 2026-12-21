module

public import J2.Pair400.Value

/-! # 分式换元对雅可比源的作用 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R S T H : Plane K}
    {a b c d e t z w J : K} {f g p q : K[X]} {i j m n l r s k : ℕ}

open MvPolynomial TwoRoots
variable {L : Type*} [Field L] {φ : K →+* L} {u v τ : L} {A : ℤ}

abbrev χ (K : Type*) [Field K] := embed K (x K)
abbrev η (K : Type*) [Field K] := embed K (y K)
abbrev Z (d : K) := embed K (factor d)
abbrev ι (K : Type*) [Field K] := TwoRoots.base K

theorem Z_eq (d : K) : Z d = (χ K-1)*ι K d⁻¹ := by
  rw [Z,factor,map_mul,map_sub,map_one]
  rfl

theorem Z_ne (hd : d ≠ 0) : Z d ≠ 0 := by
  rw [Z_eq]
  exact mul_ne_zero (sub_one_ne K) ((map_ne_zero (ι K)).mpr (inv_ne_zero hd))

theorem Bridge.read (h : Bridge P R r d p) (hd : d ≠ 0) :
    embed K (faceSide d r R) =
      χ K^(5*r)*atPair (ι K) (χ K/Z d) (levelY (ι K) p (Z d) (χ K) (η K)) P := by
  have he := h.value (ι K) (χ K) (η K) (Z_eq d).symm (Z_ne hd) (sx_ne K)
  rw [show atPair (ι K) (χ K) (η K) = embed K from at_self _] at he
  exact he

theorem du (hd : d ≠ 0) : Differential 0 (χ K/Z d) (-ι K d⁻¹/Z d^2) := by
  have hz := Z_ne hd
  refine ⟨x K,factor d,hz,(mul_div_cancel₀ _ hz).symm,?_⟩
  rw [show pderiv 0 (x K) = 1 by simp [x],
    show pderiv 0 (factor d) = MvPolynomial.C d⁻¹ by simp [factor,x],map_one]
  change (1:RatPlane K) = ι K d⁻¹*(χ K/Z d) + Z d*(-ι K d⁻¹/Z d^2)
  field_simp
  rw [Z_eq]
  simp only [one_div]
  ring1

theorem dv (hd : d ≠ 0) : Differential 1 (χ K/Z d) 0 := by
  have hz := Z_ne hd
  refine ⟨x K,factor d,hz,(mul_div_cancel₀ _ hz).symm,?_⟩
  simp [factor,x]

theorem delta₀ (hd : d ≠ 0) (p : K[X]) :
    ∃ a, Differential 0 (levelY (ι K) p (Z d) (χ K) (η K)) a := by
  have h₀ : Differential 0 (0:RatPlane K) 0 := by simpa using Differential.of_poly 0 (0:Plane K)
  have h := (du hd).chain h₀ (along p)
  have hn : embed K (x K^5) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ (sx_ne K)
  obtain ⟨a,ha⟩ := Differential.exists_div 0 (factor d^9) hn
  rw [map_pow,map_pow] at ha
  exact ⟨_,((Differential.of_poly 0 (y K)).add ((Differential.of_poly 0 (factor d)).mul h)).mul ha⟩

theorem delta₁ (hd : d ≠ 0) (p : K[X]) :
    Differential 1 (levelY (ι K) p (Z d) (χ K) (η K)) (Z d^9/χ K^5) := by
  have h₀ : Differential 1 (0:RatPlane K) 0 := by simpa using Differential.of_poly 1 (0:Plane K)
  have h := (dv hd).chain h₀ (along p)
  simp only [mul_zero,add_zero] at h
  have hZ : Differential 1 (Z d) 0 := by
    simpa [Z,factor,x] using Differential.of_poly 1 (factor d)
  have hY : Differential 1 (η K) 1 := by simpa [η,y] using Differential.of_poly 1 (y K)
  have hT : Differential 1 (Z d^9/χ K^5) 0 := by
    have hn : embed K (x K^5) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ (sx_ne K)
    refine ⟨factor d^9,x K^5,hn,?_,?_⟩
    · rw [← map_pow,← map_pow,mul_div_cancel₀ _ hn]
    simp [factor,x]
  have he := (hY.add (hZ.mul h)).mul hT
  simp only [zero_mul,mul_zero,add_zero,one_mul] at he
  exact he

def source (d J : K) := -(d⁻¹)^8*J

theorem source_ne (hd : d ≠ 0) (hJ : J ≠ 0) : source d J ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hd))) hJ

theorem rotated (hd : d ≠ 0) (hp : Bridge P R 3 d p) (hq : Bridge Q S 4 d p)
    (he : jac P Q = MvPolynomial.C J) :
    localJac 15 20 (faceSide d 3 R) (faceSide d 4 S) =
      MvPolynomial.C (source d J)*x K^31*(1-x K)^7 := by
  obtain ⟨b,hb⟩ := delta₀ hd p
  apply inj K
  have h := (du hd).bracket hb (dv hd) (delta₁ hd p) (hp.read hd) (hq.read hd)
  rw [he,at_C] at h
  rw [map_mul,map_mul,map_pow,map_pow,map_sub,map_one]
  change embed K (localJac (↑(5*3:ℕ)) (↑(5*4:ℕ)) _ _) =
    ι K (source d J)*χ K^31*(1-χ K)^7
  rw [h,source,map_mul,map_neg,map_pow,zero_mul,sub_zero]
  have hz := Z_ne hd
  have hx : χ K ≠ 0 := sx_ne K
  change -(χ K)^36 * (-ι K d⁻¹/Z d^2*(Z d^9/χ K^5))*ι K J = _
  field_simp
  rw [Z_eq]
  simp only [one_div]
  ring1

end J2.Pair400
