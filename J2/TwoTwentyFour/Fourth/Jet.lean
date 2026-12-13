module

public import J2.TwoTwentyFour.Fourth.Reverse

/-! # Cancelling the four Laurent terms at the original affine axis -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFour.Fourth
open MvPolynomial Cover Residue TwoRoots

variable {K : Type*} [Field K] {P Q : Plane K} {e : ℕ} {a b c d t w l J : K}

def drift (a b c d : K) := y K + C a⁻¹*x K^4 - C (a⁻¹*b)*x K^3 -
  C c*x K^2 - C (d*a+b*c)*x K

def moved (a b c d : K) (e : ℕ) (P : Plane K) := subst (x K) (drift a b c d) (outer e P)

private theorem division {R : Type*} [CommRing R] (x y a b c d i M L U V : R)
    (hi : i*a = 1) (hm : M = c+x*d+x^2*y) (hl : L = b+x*M) (hu : U = a+x*L)
    (hv : V = U*(-c*(M+i*L^2)-d*(2*L+x*i*L^2)-i*U^2*y)) :
    x^4*V+i*U^4-i*b*x*U^3-c*x^2*U^2-(d*a+b*c)*x^3*U = U^3 := by
  have h₁ : i*U^2 = a+2*x*L+x^2*i*L^2 := by
    rw [hu]
    linear_combination (a+2*x*L)*hi
  have h₂ : 1-i*U+i*b*x = -i*x^2*M := by
    rw [hu,hl]
    linear_combination -hi
  have h₃ : x^2*V = U*(-i*U^2*M+c*U+(d*a+b*c)*x) := by
    rw [hv]
    linear_combination U*((M-x^2*y)*h₁ + (a+2*x*L+x^2*i*L^2)*hm + c*x*hl - c*hu)
  linear_combination x^2*h₃ - U^3*h₂

structure Test (a b c d : K) (Y U V : Plane K) : Prop where
  unit : border U = Polynomial.C a
  linear : border V = Polynomial.C (-(a^2))*Polynomial.X
  jetEq : U = x K^4*Y+jet a b c d
  driftEq : x K^4*V+C a⁻¹*U^4-C (a⁻¹*b)*x K*U^3-C c*x K^2*U^2-
    C (d*a+b*c)*x K^3*U = U^3

theorem test (ha : a ≠ 0) (b c d : K) : ∃ Y U V : Plane K, Test a b c d Y U V := by
  let t := a⁻¹*(c*(c+a⁻¹*b^2)+d*(2*b))
  let Y := y K-C t
  let M := C c+x K*C d+x K^2*Y
  let L := C b+x K*M
  let U := C a+x K*L
  let V := U*(-C c*(M+C a⁻¹*L^2)-C d*(2*L+x K*C a⁻¹*L^2)-C a⁻¹*U^2*Y)
  have hu : border U = Polynomial.C a := by simp [U]
  have hi : C (σ := Fin 2) a⁻¹*C a = 1 := by rw [← map_mul,inv_mul_cancel₀ ha,map_one]
  refine ⟨Y,U,V,hu,?_,?_,?_⟩
  · have hm : border M = Polynomial.C c := by simp [M]
    have hl : border L = Polynomial.C b := by simp [L]
    have ht : a*t = c*(c+a⁻¹*b^2)+d*(2*b) := mul_inv_cancel_left₀ ha _
    have hi' := congrArg (Polynomial.C (R := K)) (inv_mul_cancel₀ ha)
    have ht' := congrArg (Polynomial.C (R := K)) ht
    simp only [map_mul,map_add,map_pow,map_one,map_ofNat] at hi' ht'
    simp only [V,Y,map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,hu,hm,hl,border_C,border_x,
      border_y]
    linear_combination Polynomial.C a*ht' -
      Polynomial.C a^2*(Polynomial.X-Polynomial.C t)*hi'
  · dsimp only [U,L,M,jet]
    ring
  · simp only [map_add,map_mul]
    exact division _ _ _ _ _ _ _ M L _ _ hi rfl rfl rfl rfl

variable {Y U V : Plane K}

theorem Test.regular (h : Test a b c d Y U V) (hr : Reg P e a b c d) :
    ∃ S : Plane K, subst (x K) U P = x K^(e*8)*S := by
  have he := congrArg (subst (x K) Y) (zoom_eq (a := 4) (b := 1) hr)
  simp only [zoom,subst_subst,jet,pow_one,map_add,map_mul,map_pow,subst_x,subst_y,subst_C] at he
  rw [h.jetEq]
  exact ⟨_,he⟩

abbrev point (U : Plane K) := (embed K (x K))⁻¹ * embed K U

theorem Test.point_ne (h : Test a b c d Y U V) (ha : a ≠ 0) : point U ≠ 0 := by
  have hu : U ≠ 0 := by
    intro he
    have ht := h.unit
    rw [he,map_zero] at ht
    exact ha (Polynomial.C_injective (ht.symm.trans (map_zero _).symm))
  exact mul_ne_zero (inv_ne_zero (sx_ne K)) ((map_ne_zero_iff _ (inj K)).mpr hu)

theorem Test.argument (h : Test a b c d Y U V) (ha : a ≠ 0) :
    (point U ^ 3)⁻¹*atPair (base K) (point U) (embed K V) (drift a b c d) =
      (embed K (x K))⁻¹ := by
  have hx := sx_ne K
  have hh := congrArg (embed K) h.driftEq
  simp only [map_add,map_mul,map_pow,map_sub] at hh
  apply mul_left_cancel₀ (pow_ne_zero 3 (h.point_ne ha))
  rw [mul_inv_cancel_left₀ (pow_ne_zero _ (h.point_ne ha))]
  simp only [point,drift,map_add,map_mul,map_pow,map_sub,at_x,at_y,at_C,base,RingHom.comp_apply]
  field_simp
  simp only [one_div]
  linear_combination hh

theorem Side.upper (h : Side P e a b c d w l) (ha : a ≠ 0) :
    Bound (dir 1 0) (moved a b c d e P) (↑(2*e:ℕ)) := by
  obtain ⟨Y,U,V,ht⟩ := test ha b c d
  obtain ⟨S,hS⟩ := ht.regular h.reg
  have hx := sx_ne K
  have hs := congrArg (embed K) hS
  rw [map_subst,map_mul,map_pow] at hs
  refine probe_bound (by decide) ha (neg_ne_zero.mpr (pow_ne_zero _ ha)) ht.unit ht.linear
    (T := U^(2*e)*S) ?_
  rw [readAt,dir_zero,dir_one,neg_zero,zpow_zero,one_mul,zpow_neg_one,moved,at_subst,at_x,
    outer,at_flip h.strip _ (ht.point_ne ha),ht.argument ha,turn,at_reindex h.diag _
      (inv_ne_zero hx),dir_zero,dir_one,zpow_neg_one,inv_inv]
  rw [show embed K (x K)*point U = embed K U from mul_inv_cancel_left₀ hx _]
  rw [show base K = (embed K).comp C from rfl,hs,zpow_natCast,inv_pow,inv_mul_cancel_left₀
    (pow_ne_zero _ hx),map_mul,map_pow,zpow_neg,zpow_natCast,point,mul_pow,inv_pow,mul_assoc]

end J2.TwoTwentyFour.Fourth
