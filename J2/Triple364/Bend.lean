module

public import J2.Triple364.Branch

/-! # The unique monic quartic after centering the physical coordinate -/

@[expose] public section
noncomputable section
namespace J2.Triple364
open MvPolynomial Residue IntegralAxis TwoRoots
open scoped Classical

variable {K : Type*} [Field K] {P Q U V H W : Plane K} {f R : Polynomial K}
    {e p n k a b i m j l r s c : ℕ} {J z u t B D L : K}

def point (u t B D L : K) : Plane K :=
  C u+C t*x K^5+C B*x K^10+C D*x K^15+C L*x K^20+x K^21*y K

def quartic (u t B D L : K) : Polynomial K :=
  let A := Polynomial.C u⁻¹*(Polynomial.X-Polynomial.C t)
  A^4-Polynomial.C (4*(B*u⁻¹))*A^2-Polynomial.C (4*(D*u⁻¹))*A+
    Polynomial.C (2*(B*u⁻¹)^2-4*(L*u⁻¹))

set_option maxHeartbeats 2000000 in
theorem point_value (hu : u ≠ 0) (t B D L : K) :
    ∃ V : Plane K, border V = Polynomial.C (-4*u⁻¹)*Polynomial.X ∧
      X₀ K * embed K V +
      atPair (base K) (((X₀ K)^5)⁻¹*embed K (point u t B D L)) (X₀ K * embed K V)
        (along (quartic u t B D L)) = ((X₀ K)^5)⁻¹^4 := by
  let T := C u⁻¹*y K
  let M := C (D*u⁻¹)+x K^5*(C (L*u⁻¹)+x K*T)
  let H := C (B*u⁻¹)+x K^5*M
  let V := -4*T-x K^4*M*(6*H-2*C (B*u⁻¹))+4*x K^4*C (D*u⁻¹)*H-
    4*x K^14*H^2*M-x K^19*H^4
  refine ⟨V,?_,?_⟩
  · simp [V,T,border_x,map_ofNat]
    ring
  have hx := sx_ne K
  have hn := (map_ne_zero_iff (base K) (base K).injective).mpr hu
  have hb : ∀ a : K, embed K (C a) = base K a := fun _ => rfl
  have hw : base K u⁻¹ * (((X₀ K)^5)⁻¹*embed K (point u t B D L) - base K t) =
      ((X₀ K)^5)⁻¹ + X₀ K^5*embed K H := by
    simp only [point,H,M,T,map_add,map_mul,map_pow,hb,map_inv₀,X₀]
    field_simp
    ring
  simp only [quartic,along_X,along_C,map_add,map_sub,map_pow,map_mul,at_C,at_x,hw]
  have he : ∀ r s : RatPlane K, ∀ u₀ b d l : RatPlane K,
      r ≠ 0 → s = r^5 → let M := d+s*(l+r*u₀)
                        let H := b+s*M
                        let V := -4*u₀-r^4*M*(6*H-2*b)+4*r^4*d*H-4*r^14*H^2*M-r^19*H^4
                        r*V+((s⁻¹+s*H)^4-4*b*(s⁻¹+s*H)^2-4*d*(s⁻¹+s*H)+(2*b^2-4*l)) = s⁻¹^4 := by
    rintro r _ u₀ b d l hr rfl
    dsimp only
    field_simp
    ring
  simpa only [V,H,M,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,hb,X₀] using
    he (X₀ K) (X₀ K^5) (embed K T) (base K (B*u⁻¹)) (base K (D*u⁻¹))
      (base K (L*u⁻¹)) hx rfl

end J2.Triple364
