module

public import J2.DoubleOctuple.Forms
import J2.Local.Improve

/-! # Reading the Jacobian modulo the fitted quadratic -/

@[expose] public section
noncomputable section
namespace J2.DoubleOctuple
open Polynomial Residue FourClusters

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H G R S T : Plane K} {f L A B D u p : K[X]} {z w a b c J v : K} {i j k n m l N : ℕ}

open MvPolynomial

omit [CharZero K] [IsAlgClosed K]

theorem radial_monomial (E : ℤ) (n : ℕ) (a : K) :
    radial E (MvPolynomial.C a*x K^n) =
      ((E : Plane K)-(n : Plane K))*(MvPolynomial.C a*x K^n) := by
  rw [radial,pderiv_C_mul,mul_left_comm (x K),scaled_diff_pow,pderiv_X_self,mul_one]
  ring

theorem crossed (U V T R S H : Plane K) (hr : radial 88 R = 0)
    (hs : radial 132 S = H) (h₁ : pderiv 1 R = 0) (h₂ : pderiv 1 S = 0) :
    T ∣ localJac 88 132 (T*U+R) (T*V+S) + (pderiv 1 T)*U*H := by
  have hP : radial 88 (T*U+R) = T*radial 88 U - x K*pderiv 0 T*U := by
    simp only [radial,map_add,pderiv_mul] at hr ⊢
    linear_combination hr
  have hQ : radial 132 (T*V+S) = T*radial 132 V - x K*pderiv 0 T*V + H := by
    simp only [radial,map_add,pderiv_mul] at hs ⊢
    linear_combination hs
  rw [localJac,hP,hQ,map_add,map_add,h₁,h₂,pderiv_mul,pderiv_mul]
  refine ⟨radial 88 U*(pderiv 1 T*V+T*pderiv 1 V)-x K*pderiv 0 T*U*pderiv 1 V
    -pderiv 1 U*(T*radial 132 V-x K*pderiv 0 T*V+H)-pderiv 1 T*U*radial 132 V,?_⟩
  ring

theorem Forms.source (h : Forms P Q U V p J a b c) :
    quad p ∣ MvPolynomial.C J*x K^214 + 2*y K*U*(MvPolynomial.C b*x K^131) := by
  have hd (a : K) (n : ℕ) : pderiv 1 (MvPolynomial.C a*x K^n) = 0 := by
    rw [pderiv_C_mul,pderiv_pow]
    simp [x]
  have he : radial 88 (MvPolynomial.C a*x K^88) = 0 := by
    rw [radial_monomial]
    norm_num
  have hf : radial 132 (MvPolynomial.C b*x K^131 + MvPolynomial.C c*x K^132) =
      MvPolynomial.C b*x K^131 := by
    rw [show ∀ R S : Plane K, radial 132 (R+S) = radial 132 R + radial 132 S by
      intros; simp only [radial,map_add]; ring,radial_monomial,radial_monomial]
    norm_num
  have hj := crossed U V (quad p) _ _ _ he hf (hd ..) (by rw [map_add,hd,hd,add_zero])
  have hg : pderiv 1 (quad p) = 2*y K := by
    rw [quad,map_sub,pderiv_pow,along_dy]
    simp [y]
  rwa [← h.first,← h.second,h.equation,hg] at hj

end J2.DoubleOctuple
