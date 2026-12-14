module

public import J2.Pivot.Lift
public import J2.Coefficients.Division

/-! # Vertical fibers over a ring homomorphism and specialization at zero -/

@[expose] public section
noncomputable section
namespace J2.Pivot
open Polynomial

variable {K L : Type*} [Field K] [Field L] {R S : Type*} [CommRing R] [CommRing S]
    {P Q : Plane K} {p q : Polynomial K} {m n i : ℕ} {a b : R} {u v : L}

def fiber (j : K →+* R) (x : R) : Plane K →+* Polynomial R :=
  MvPolynomial.eval₂Hom (C.comp j) (fun i => if i = 0 then C x else X)

@[simp] theorem fiber_C (j : K →+* R) (a : R) (z : K) :
    fiber j a (MvPolynomial.C z) = C (j z) := by simp [fiber]

@[simp] theorem fiber_x (j : K →+* R) (a : R) :
    fiber j a (x K) = C a := by simp [fiber,x]

@[simp] theorem fiber_y (j : K →+* R) (a : R) :
    fiber j a (y K) = X := by simp [fiber,y]

theorem fiber_coeff (j : K →+* R) (a : R) (P : Plane K) (i : ℕ) :
    (fiber j a P).coeff i = (slice P i).eval₂ j a := by
  have ha : ∀ t : Exponent, ∀ z : K,
      (fiber j a (MvPolynomial.monomial t z)).coeff i =
      eval₂RingHom j a (slice (MvPolynomial.monomial t z) i) := by
    intro t z
    rw [monomial_pair,map_mul,map_mul,map_pow,map_pow,fiber_C,fiber_x,fiber_y,slice_scale,
      slice_xy,← map_pow,← mul_assoc,← map_mul,coeff_C_mul_X_pow]
    split <;> simp_all [eq_comm]
  have hsum : slice (∑ t ∈ P.support, MvPolynomial.monomial t (P.coeff t)) i =
      ∑ t ∈ P.support, slice (MvPolynomial.monomial t (P.coeff t)) i := by
    simp only [slice,stripe,map_sum]
  change _ = eval₂RingHom j a _
  rw [P.as_sum,map_sum,finsetSum_coeff,hsum,map_sum]
  exact Finset.sum_congr rfl fun _ _ => ha _ _

theorem fiber_map (j : K →+* R) (w : R →+* S) (a : R) (P : Plane K) :
    (fiber j a P).map w = fiber (w.comp j) (w a) P := by
  ext i
  rw [coeff_map,fiber_coeff,fiber_coeff,hom_eval₂]

theorem fiber_zero (j : K →+* R) (P : Plane K) :
    fiber j 0 P = (border P).map j := by
  ext i
  rw [coeff_map,← slice_border,fiber_coeff]
  simpa using eval₂_at_apply (p := slice P i) j 0

theorem fiber_dy (j : K →+* R) (a : R) (P : Plane K) :
    fiber j a (MvPolynomial.pderiv 1 P) = derivative (fiber j a P) := by
  ext i
  rw [coeff_derivative,fiber_coeff,fiber_coeff,slice_dy,eval₂_mul,eval₂_add,eval₂_one,eval₂_natCast]
  ring

theorem fiber_degree (ht : Bound (axis 1) P m) (j : K →+* R) (a : R) :
    (fiber j a P).natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [fiber_coeff,ht.slice_zero (by omega),eval₂_zero]

namespace Point

theorem specialize (h : Point K L) (P : Plane K) {n : ℕ} (hn : 0 < n) :
    h.Lift (fiber h.ι (h.e^n) P) (border P) := by
  refine ⟨fiber h.incl (h.t^n) P,?_,?_⟩
  · rw [fiber_map,map_pow]; rfl
  rw [fiber_map,map_pow,h.red,zero_pow hn.ne',fiber_zero]

end Point

end J2.Pivot
