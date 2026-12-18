module

public import J2.Split360.Primitives
public import J2.Split360.Expansion

/-! # The two residual numerators must admit polynomial primitives -/

@[expose] public section
noncomputable section
namespace J2.Split360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w e x₀ y₀ J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}

theorem constraints (h : Face 3 4 15 1 75 P Q (shape b e^5) J)
    (hb : b ≠ 0) (he : e ≠ 0) (hd : e ≠ b) (ht : Numerators P b e L A) :
    (∃ U, 3*(X-C e)*pair b*derivative U+(pair b-5*(X-C e)*derivative (pair b))*U=L) ∧
    (∃ V, (X-C e)*pair b*derivative V+(-(2*(X-C e)*derivative (pair b)))*V=A) := by
  have dn : pair b ≠ 0 := mul_ne_zero X_ne_zero (X_sub_C_ne_zero _)
  have hn : shape b e ≠ 0 := mul_ne_zero (X_sub_C_ne_zero e) (pow_ne_zero _ dn)
  have hp : border P = shape b e^15 := by rw [h.first,← pow_mul]
  have hj : localJac 45 60 P Q = MvPolynomial.C J*x K^104 := h.equation
  constructor
  · obtain ⟨k,W,V,_,w,hv⟩ := positive (E:=45) (m:=44) (d:=1) hn hp hj
      rfl rfl (by decide) (by decide)
    apply primitive₁ (regular₁ hb he hd) dn (derivative_X_sub_C _) h.jn hn rfl (V:=V) (k:=k)
    have h₀ : shape b e^30*pair b^2*L = shape b e*Z P := by rw [ht.first,shape];ring
    apply mul_left_cancel₀ (pow_ne_zero 30 hn)
    norm_num at hv
    linear_combination 2025*shape b e^30*hv - 46*C J*shape b e*w.second +
      46*C J*shape b e^k*h₀
  obtain ⟨k,W,V,_,w,hv⟩ := positive (E:=15) (m:=14) (d:=3) hn hp hj
    rfl rfl (by decide) (by decide)
  apply primitive₃ (regular₃ hb he hd) h.jn hn (V:=V) (k:=k)
  have h₀ : shape b e^60*A = (X-C e)*pair b^3*shape b e*U4 P := by rw [ht.next,shape];ring
  apply mul_left_cancel₀ (pow_ne_zero 60 hn)
  norm_num at hv
  linear_combination 151875*(X-C e)*pair b^3*shape b e^60*hv -
    16*C J*(X-C e)*pair b^3*shape b e*w.last + 16*C J*shape b e^k*h₀

end J2.Split360
