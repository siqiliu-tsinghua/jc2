module

public import J2.TwoTwenty.Outer
public import J2.Trace.ConstantSlice

/-! # The fourth coefficient of the physical prefix from polynomial exactness -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {r s : ℕ} {δ J : K} {p : Polynomial K}

/-- 420 times the primitive of w³(w+d)³ from zero to w. -/
def prefixPoly {R : Type*} [CommRing R] (d w : R) : R :=
  60*w^7+210*d*w^6+252*d^2*w^5+105*d^3*w^4

theorem primitive_dy (δ : K) :
    pderiv 1 (prefixPoly (C δ*x K) (y K)) = 420*(y K)^3*(y K+C δ*x K)^3 := by
  have h (n : ℕ) [n.AtLeastTwo] : pderiv 1 (OfNat.ofNat n : Plane K) = 0 := by
    rw [← map_ofNat (C : K →+* Plane K) n,pderiv_C]
  simp [prefixPoly,h,x,y,Derivation.leibniz_pow]
  ring

def primitive (J δ : K) := C (-J)*x K^31*prefixPoly (C δ*x K) (y K)

theorem source_derivative (h : Form r s P Q δ J) (hrs : r+s = 7) :
    localJac ↑(r*5:ℕ) ↑(s*5:ℕ) (outer r P) (C 420*outer s Q) =
      pderiv 1 (primitive J δ) := by
  rw [localJac_C_mul,h.outer_source hrs,primitive,pderiv_mul,primitive_dy,weight]
  rw [show pderiv 1 (C (-J)*x K^31) = 0 by simp [x],map_ofNat]
  ring

theorem fourth [CharZero K] (h : Form r s P Q δ J) (hrs : r+s = 7)
    (hp : Light.Deep 5 (r*5) (subst (x K) (y K+along p) (outer r P)))
    (hq : Light.Deep 5 (s*5) (subst (x K) (y K+along p) (outer s Q))) :
    (prefixPoly (Polynomial.C δ*Polynomial.X) p).coeff 4 = 0 := by
  have hq' : Light.Deep 5 (s*5) (subst (x K) (y K+along p) (C 420*outer s Q)) := by
    rw [map_mul,subst_C]
    exact Bound.C_mul hq _
  have he := Trace.regular_resonance (source_derivative h hrs) (outer_bounds ..).left
    ((outer_bounds ..).left.C_mul _) hp hq'
  change (constantSlice _).coeff _ = (constantSlice _).coeff _ at he
  simp only [primitive,prefixPoly,map_add,map_mul,map_pow,map_ofNat,subst_C,subst_x,subst_y,
    constantSlice_x,constantSlice_y,constantSlice_C,constantSlice_along,zero_add,show
    r*5+s*5 = 4+31 by omega] at he
  rw [mul_assoc,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow_mul] at he
  simp at he
  simpa [prefixPoly] using he.resolve_left h.jn

end J2.TwoTwenty
