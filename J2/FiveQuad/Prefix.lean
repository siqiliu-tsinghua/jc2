module

public import J2.FiveQuad.Weights

/-! # The first surviving row of the two quintic weights -/

@[expose] public section
noncomputable section
namespace J2.FiveQuad
open Polynomial Residue Poles LightJet

variable {K : Type*} [Field K] {P Q R G U V T H : Plane K} {f A B : Polynomial K}
    {z a b t v J d : K} {m n i j k l N : ℕ} {p q : K}

theorem identity {R : Type*} [CommRing R] (z p q a b x W w k Y : R)
    (hY : Y = z+x*w) (hw : w = p+x*k) (hk : k = q+x*W) :
    (Y+(b-a)*x^3)^2*Y^3+(-5*z*p)*(x*((Y+(b-a)*x^3)*Y^2))+
      5*z^2*(p^2-z*q)*(x^2*Y)+-z^5 =
    x^3*(5*z^4*W+5*z^3*k*(2*w-p)+5*z^2*w*((w-p)*(2*w-p)-z*q)+
      x*(5*z*w^3*(w-p)+x*w^5)+(b-a)*(2*Y^4+(b-a)*x^3*Y^3-5*z*p*x*Y^2)) := by
  rw [hY]
  linear_combination 5*z^4*x^2*hk + (5*z^4*x+5*z^3*x^2*(2*w-p))*hw

def loc (z p q : K) (T : Plane K) :=
  (zoom 3 1 (K := K)).comp ((subst (x K) (translate p q T)).comp (center z))

def image (z p q : K) (T : Plane K) (G : Plane K) (l : ℕ) (A : Polynomial K) : Prop :=
  ∃ U, loc z p q T G = x K^l*U ∧ border U = A

theorem image.mul (h : image z p q T P m A) (g : image z p q T Q n B) :
    image z p q T (P*Q) (m+n) (A*B) := by
  obtain ⟨U,hu,rfl⟩ := h
  obtain ⟨V,hv,rfl⟩ := g
  exact ⟨U*V,by rw [map_mul,hu,hv,pow_add]; ring,map_mul ..⟩

theorem loc_line (z p q a : K) (T : Plane K) :
    loc z p q T (line a) =
    MvPolynomial.C z+x K*(MvPolynomial.C p+x K*(MvPolynomial.C q+
      x K*(y K+zoom 3 1 T-MvPolynomial.C a))) := by
  simp [loc,center,line,translate,zoom]; ring

theorem line_image (z p q a : K) (T : Plane K) : image z p q T (line a) 0 (C z) := by
  exact ⟨_,by rw [pow_zero,one_mul],by rw [loc_line]; simp⟩

def front (z a b t : K) :=
  C z^4*(5*(X+C t)-2*C a-3*C b)

theorem front_degree [CharZero K] (hz : z ≠ 0) (a b t : K) :
    (front z a b t).natDegree = 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (by unfold front; compute_degree!)
  rw [front,← map_pow,coeff_C_mul]
  simp only [coeff_sub,coeff_add,coeff_ofNat_mul,coeff_X_one,coeff_C,one_ne_zero,
    ite_false]
  exact mul_ne_zero (pow_ne_zero _ hz) (by norm_num)

theorem fifth_image (z p q a b : K) (T : Plane K) :
    image z p q T (fifth z p q a b) 3 (front z a b ((border T).eval 0)) := by
  let W := y K+zoom 3 1 T-MvPolynomial.C b
  let k := MvPolynomial.C q+x K*W
  let w := MvPolynomial.C p+x K*k
  let Y := loc z p q T (line b)
  have hh : Y = MvPolynomial.C z+x K*w := loc_line ..
  have ha : loc z p q T (line a) = Y+(MvPolynomial.C b-MvPolynomial.C a)*x K^3 := by
    rw [loc_line]
    unfold Y; rw [loc_line]; ring
  have he := identity (MvPolynomial.C z) (MvPolynomial.C p) (MvPolynomial.C q)
    (MvPolynomial.C a) (MvPolynomial.C b) (x K) W w k Y hh rfl rfl
  have hC (c : K) : loc z p q T (MvPolynomial.C c) = MvPolynomial.C c := by
    simp [loc,center,zoom]
  have hx : loc z p q T (x K) = x K := by simp [loc,center,zoom]
  unfold image
  simp only [fifth,map_add,map_mul,map_pow,hC,ha,hx,map_neg,map_ofNat,map_sub]
  refine ⟨_,he,?_⟩
  have hy : border Y = C z := by rw [hh]; simp
  have hk : border k = C q := by simp [k]
  have hw : border w = C p := by simp [w]
  simp [map_ofNat,hy,hk,hw,W,zoom_border (by decide : 0 < 3) (by decide : 0 < 1),front]
  ring

end J2.FiveQuad
