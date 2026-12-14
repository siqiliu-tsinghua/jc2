module

public import J2.TwoForty.Fifteen.Tilt
public import J2.Discriminant.Necessary

/-! # Two centered spectral identities with polynomial denominators cleared -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.Fifteen
open Polynomial Discriminant

variable {K : Type*} [Field K] {A B T D E F G N W : Polynomial K} {J u L a c : K} {r m n : ℕ}

/-- Coefficients of the quartic source in the coordinate reciprocal to the returned one. -/
structure Spectrum (A B T D E F G : Polynomial K) (J u L a c : K) : Prop where
  angle : Angle A D J
  value : B.coeff 0 = u*A.coeff 1
  one : B*derivative D+2*A*derivative E-3*derivative B*D-2*derivative A*E = C (J*u)
  two : B*derivative E-2*derivative B*E+2*A*derivative F-derivative A*F-3*derivative T*D = -C (J*L)
  three : 2*A*derivative G+B*derivative F-2*derivative T*E-derivative B*F = C (J*(a*c))
  four : B*derivative G-derivative T*F = C (J*a)

theorem Slab.bound {e i : ℕ} {P : Plane K} (h : Slab r e P) :
    (coeffX P i).natDegree ≤ (5-r)*e+i*r := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeffX_coeff]
  by_contra hn
  have ht := h.side _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right,mul_neg,mul_one,← Nat.cast_mul] at ht
  omega

theorem Slab.degree {e : ℕ} {P : Plane K} (h : Slab r e P) :
    (border P).natDegree = (5-r)*e := by
  rw [← coeffX_zero]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · simpa only [zero_mul,add_zero] using h.bound (i := 0)
  rw [coeffX_coeff]
  exact h.low

open TwoRoots in
theorem Rows.spectrum [CharZero K] {P Q : Plane K} (h : Rows r P Q J u L a c) :
    Spectrum (border P) (coeffX P 1) (coeffX P 2) (border Q)
      (coeffX Q 1) (coeffX Q 2) (coeffX Q 3) J u L a c := by
  have he := h.source
  have ht := congrArg border he
  rw [border_localJac,target_eq] at ht
  norm_num at ht
  have h₁ := congrArg (fun P => coeffX P 1) he
  have h₂ := congrArg (fun P => coeffX P 2) he
  have h₃ := congrArg (fun P => coeffX P 3) he
  have h₄ := congrArg (fun P => coeffX P 4) he
  have hs : ∀ i : ℕ, 3 < i → coeffX Q i = 0 := fun _ hi => h.big.box.left.coeffX_zero (by omega)
  have hp : ∀ i : ℕ, 2 < i → coeffX P i = 0 := fun _ hi => h.small.box.left.coeffX_zero (by omega)
  simp only [target,coeffX_add,coeffX_sub,coeffX_x_vertical] at h₁ h₂ h₃ h₄
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_radial] at h₁ h₂ h₃ h₄
  norm_num [hs,hp] at h₁ h₂ h₃ h₄
  have hr : r ≤ 3 := by rcases h.allowed with rfl|rfl|rfl <;> decide
  exact ⟨⟨by rw [h.small.degree];omega,by rw [h.small.degree,h.big.degree];omega,h.a₀,h.b₀,h.jn,
    by linear_combination ht⟩,h.c₀,by rw [map_mul];linear_combination h₁,
    by rw [map_mul];linear_combination h₂,by rw [map_mul,map_mul];linear_combination h₃,
    by rw [map_mul];linear_combination h₄⟩

/-- Numerators of the translated value, its derivative, and the translated linear term. -/
def delta (A B T : Polynomial K) := 4*A*T-B^2
def slopeNum (A N : Polynomial K) := A*derivative N-derivative A*N
def linearNum (A B D E F : Polynomial K) := 4*A^2*F-4*A*B*E+3*D*B^2

def quartic (A B : Polynomial K) (J u L a c : K) :=
  C J*(X*B^4-C u*(2*A*B^3)-C L*(4*A^2*B^2)-C (a*c)*(8*A^3*B)+C a*(16*A^4))

def quadratic (A B : Polynomial K) (J u L : K) :=
  C J*(6*X*B^2-C u*(6*A*B)-C L*(4*A^2))

set_option maxHeartbeats 600000 in
theorem Spectrum.product (h : Spectrum A B T D E F G J u L a c) :
    slopeNum A (delta A B T)*linearNum A B D E F = -quartic A B J u L a c := by
  simp only [slopeNum,delta,linearNum,quartic,derivative_sub,derivative_mul,derivative_pow,
    derivative_ofNat]
  have h₁ := h.one
  have h₂ := h.two
  have h₃ := h.three
  have h₄ := h.four
  simp only [map_mul] at h₁ h₂ h₃ h₄ ⊢
  push_cast
  simp only [map_ofNat]
  linear_combination -B^4*h.angle.eqn + 2*A*B^3*h₁ - 4*A^2*B^2*h₂ +
    8*A^3*B*h₃ - 16*A^4*h₄

set_option maxHeartbeats 500000 in
theorem Spectrum.variance (h : Spectrum A B T D E F G J u L a c) :
    2*A*derivative (linearNum A B D E F)-5*derivative A*linearNum A B D E F-
      3*D*slopeNum A (delta A B T) = quadratic A B J u L := by
  simp only [slopeNum,delta,linearNum,quadratic,derivative_sub,derivative_add,
    derivative_mul,derivative_pow,derivative_ofNat]
  have h₁ := h.one
  have h₂ := h.two
  simp only [map_mul] at h₁ h₂
  push_cast
  simp only [map_ofNat]
  linear_combination 6*B^2*h.angle.eqn - 6*A*B*h₁ + 4*A^2*h₂

end J2.TwoForty.Fifteen
