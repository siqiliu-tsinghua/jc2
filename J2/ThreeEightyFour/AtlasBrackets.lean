module

public import J2.ThreeEightyFour.AtlasNormalFaces

/-! # Four identities and a Jacobian bound before and after substitution -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

variable {I M : Plane K}

variable {F : Plane K}

variable {Y : Plane K} {κ ρ : K}

variable {q r₀ e₀ : K}

structure Brackets (S I M D F Y V R : Plane K) (e : K) : Prop where
  m : M = V-2*(R*Y)+R^2*F
  i : I = Y-R*F+y K*M
  s : S = F+2*y K*(Y-R*F)+y K^2*M
  det : Y^2-F*V = D
  bound : Bound (dir 1 1) (jac S D-C e*jac I M) 5

theorem Bend.brackets [CharZero K] (u : Bend N F M Y V z v κ ρ) (h : Reduced P Q S I M D N F z v d e) (hr : Bound (dir 1 1) R 5)
    (hj : localJac 16 24 P Q = C J*x K^33*R) :
    Brackets (flip 8 S) (flip 7 I) (flip 6 M) (flip 5 D) (flip 4 F)
      (flip 4 Y) (flip 4 V) (slopeLine z v κ ρ) e :=
  ⟨u.reverse_m h,by rw [h.reverse_i,u.reverse_n h],by rw [h.reverse_s,u.reverse_n h],
    u.reverse_d h,h.data.reverse_bound hr hj⟩

theorem jac_shear (a d z : K) : jac (shear a d z) (C d*y K) = C (a*d) := by
  rw [shear,jac_C_mul_right,jac_sub_left,jac_C_mul_left,jac_C_mul_left,jac_self,jac_x]
  simp [y,mul_comm]

theorem push_jac (a d z : K) (P Q : Plane K) :
    jac (push a d z P) (push a d z Q) = push a d z (jac P Q)*C (a*d) := by
  rw [push,jac_subst,jac_shear]

theorem rescale_bound (h : Bound (dir 1 1) (jac S D-C e*jac I M) 5)
    (he : e*c = r₀*d) (a z : K) :
    Bound (dir 1 1) (jac (C c*push a d z S) (C (d^2*c^2)*push a d z D)-
      C r₀*jac (C (d*c)*push a d z I) (C (d^2*c)*push a d z M)) 5 := by
  have ht : Bound (dir 1 1) (push a d z (jac S D-C e*jac I M)) 5 :=
    h.subst (shear_total a d z).bound ((bound_y K _).C_mul d)
  have hh := ht.C_mul (d^2*c^3*(a*d))
  rw [map_sub,map_mul (push a d z),push_C] at hh
  convert hh using 1
  rw [jac_C_mul_left,jac_C_mul_right,jac_C_mul_left,jac_C_mul_right,push_jac,push_jac]
  simp only [map_mul,map_pow]
  have hu := congrArg (C : K →+* Plane K) he
  rw [map_mul,map_mul] at hu
  linear_combination C d^3*C c^2*C a*push a d z (jac I M)*hu

theorem Brackets.rescale (h : Brackets S I M D F Y V R e)
    (he : e*c = r₀*d) (a z : K) :
    Brackets (C c*push a d z S) (C (d*c)*push a d z I) (C (d^2*c)*push a d z M)
      (C (d^2*c^2)*push a d z D) (C c*push a d z F) (C (d*c)*push a d z Y)
      (C (d^2*c)*push a d z V) (C d*push a d z R) r₀ := by
  refine ⟨?_,?_,?_,?_,rescale_bound h.bound he _ _⟩
  · rw [h.m]
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat]
    ring
  · rw [h.i]
    simp only [map_add,map_sub,map_mul,map_pow,push_y]
    ring
  · rw [h.s]
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,push_y]
    ring
  · rw [← h.det]
    simp only [map_sub,map_mul,map_pow]
    ring

end J2.ThreeEightyFour.Atlas
