module

public import J2.FoldPlane.Moment

/-! # Removing the nonzero amplitude before specializing a square relation -/

@[expose] public section
noncomputable section
namespace J2.FoldPlane
open MvPolynomial Residue Fold

variable {K : Type*} [Field K] {P Q R U V W : Plane K} {J b z : K}
    {i j k m n r s a d : ℕ}
variable {H : Polynomial K} {A B D E M N : Plane K}
variable {T Z : Plane K} {c t u v : K}

/-- The derivation holding A fixed. -/
def alongA (A F : Plane K) :=
  pderiv 1 A*pderiv 0 F-pderiv 0 A*pderiv 1 F

theorem along_mul (A P Q : Plane K) :
    alongA A (P*Q) = alongA A P*Q+P*alongA A Q := by
  simp only [alongA,pderiv_mul]; ring

theorem along_self (A : Plane K) : alongA A A = 0 := by unfold alongA; ring

theorem along_scale (A P : Plane K) (z : K) : alongA A (C z*P) = C z*alongA A P := by
  simp only [alongA,pderiv_C_mul]; ring

theorem along_sub (A P Q : Plane K) : alongA A (P-Q) = alongA A P-alongA A Q := by
  simp only [alongA,map_sub]; ring

theorem along_dvd (A : Plane K) (h : x K^(n+1) ∣ P) : x K^n ∣ alongA A P := by
  obtain ⟨D,rfl⟩ := h
  rw [along_mul]
  have he : x K^n ∣ alongA A (x K^(n+1)) := by
    rw [alongA,pderiv_pow,pderiv_pow,Nat.add_sub_cancel]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  exact dvd_add (dvd_mul_of_dvd_left he _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)

theorem along_rel (h : Agree (n+1) P (Q+A*R)) :
    Agree n (alongA A P) (alongA A Q+A*alongA A R) := by
  have he := along_dvd A (show x K^(n+1) ∣ P-(Q+A*R) from h)
  have hg : alongA A (Q+A*R) = alongA A Q+alongA A (A*R) := by
    simp only [alongA,map_add]; ring
  rw [along_sub,hg,along_mul,along_self,zero_mul,zero_add] at he
  exact he

theorem along_zero (h : Agree (n+1) P (Q+A*R)) : border A ∣ border P-border Q := by
  have hh := coeffX_eq h (Nat.succ_pos n)
  rw [coeffX_zero,coeffX_zero,map_add,map_mul] at hh
  exact ⟨_,by rw [hh,add_sub_cancel_left]⟩

/-- A homogeneous differential consequence of B² = c T on A = 0.
    Unlike the original equation it is linear in B and its derivatives. -/
def test (A T B : Plane K) :=
  4*T^2*alongA A (alongA A B) -
    B*(2*T*alongA A (alongA A T)-(alongA A T)^2)

theorem tangent (hc : c ≠ 0) (h : Agree 3 (B^2) (C c*T+A*R)) :
    border A ∣ border (test A T B) := by
  have h₀ := along_zero h
  have h₁ := along_zero (along_rel h)
  have h₂ := along_zero (along_rel (along_rel h))
  have he : alongA A (B^2) = C 2*(B*alongA A B) := by
    rw [sq,along_mul,map_ofNat]; ring
  rw [he,along_scale] at h₁
  rw [he,along_scale,along_mul,along_scale A T c,along_scale] at h₂
  simp only [map_add,map_mul,map_pow,border_C,map_ofNat] at h₀ h₁ h₂
  obtain ⟨u,hu⟩ := h₀
  obtain ⟨v,hv⟩ := h₁
  obtain ⟨w,hw⟩ := h₂
  let b := border B
  let b₁ := border (alongA A B)
  let b₂ := border (alongA A (alongA A B))
  let t := border T
  let t₁ := border (alongA A T)
  let d := Polynomial.C c
  let L := -4*d*t*b₂+4*b*b₁^2
  let M := -b*(d*t₁+2*b*b₁)
  let N := 2*b*d*t
  refine ⟨(L*u+M*v+N*w)*Polynomial.C (c^2)⁻¹,?_⟩
  apply mul_right_cancel₀ (Polynomial.C_ne_zero.mpr (pow_ne_zero 2 hc))
  rw [mul_assoc,mul_assoc,← Polynomial.C_mul,inv_mul_cancel₀ (pow_ne_zero 2 hc),
    map_one,mul_one]
  simp only [test,map_sub,map_mul,map_pow,map_ofNat]
  linear_combination (norm := (dsimp [L,M,N,b,b₁,b₂,t,t₁,d]; ring)) L*hu+M*hv+N*hw

theorem test_at_double (h : x K^2 ∣ B) :
    border (test A T B) =
      8*(border T)^2*Polynomial.derivative (border A)^2*coeffX B 2 := by
  obtain ⟨L,rfl⟩ := h
  have hx : alongA A (x K) = pderiv 1 A := by
    simp [alongA,x,pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1)]
  have he : coeffX (x K^2*L) 2 = border L := by
    rw [← coeffX_zero L]
    exact coeffX_pad L 2 0
  have h₂ : border (alongA A (alongA A (x K^2*L))) = 2*border (pderiv 1 A)^2*border L := by
    simp only [sq,along_mul,hx,map_mul,map_add,border_x,mul_zero,zero_mul,zero_add,add_zero,
      show ∀ U V : Plane K, alongA A (U+V) = alongA A U+alongA A V from
        fun U V => by simp only [alongA,map_add]; ring]
    ring
  rw [test,map_sub,map_mul,map_mul,map_ofNat,map_pow,h₂,map_mul,map_mul,map_pow,border_x,border_dy,he]
  ring

end J2.FoldPlane
