module

public import J2.TwinFour.LightBounds
public import J2.TwoRoots.Differential

/-! # A fifth-order bound for the bracket along either regular light arc -/

@[expose] public section
noncomputable section
namespace J2.TwinFour
open MvPolynomial Residue TwoRoots

variable {K : Type*} [Field K] {P Q T U V W A B L M N : Plane K}
    {a b s t c d e l p r J : K} {f g h G : Polynomial K} {i j k m n : ℕ}
    {σ τ : Plane K →+* RatPlane K}

namespace Atlas
variable (q : Atlas K)

theorem reciprocal : Differential 0 ((embed K (x K))⁻¹)
    (-((embed K (x K))⁻¹)^2) ∧ Differential 1 ((embed K (x K))⁻¹) 0 := by
  have hx := sx_ne K
  constructor
  · refine ⟨1,x K,hx,by rw [map_one,mul_inv_cancel₀ hx],?_⟩
    rw [show pderiv 0 (x K) = 1 by simp [x],Derivation.map_one_eq_zero,map_zero,map_one]
    field_simp
    ring
  exact ⟨1,x K,hx,by rw [map_one,mul_inv_cancel₀ hx],by simp [x]⟩

def ordinate (g : Polynomial K) :=
  base K q.z*(embed K (x K))⁻¹+base K q.l+embed K (x K)*embed K (path g)

theorem speed (g : Polynomial K) :
    (∃ r, Differential 0 (q.ordinate g) r) ∧
      Differential 1 (q.ordinate g) (embed K (x K)^5) := by
  have hc (i : Fin 2) := (((Differential.of_poly i (C q.z)).mul
    (show Differential i ((embed K (x K))⁻¹)
      (if i = 0 then -((embed K (x K))⁻¹)^2 else 0) by
      fin_cases i
      · exact reciprocal.1
      exact reciprocal.2)).add (Differential.of_poly i (C q.l))).add
        ((Differential.of_poly i (x K)).mul (Differential.of_poly i (path g)))
  refine ⟨⟨_,hc 0⟩,?_⟩
  have hh := hc 1
  have hv : pderiv 1 (path g) = x K^4 := by
    simp [path,along_dy,x,y]
  rw [hv,pderiv_C,pderiv_C,show pderiv 1 (x K) = 0 by simp [x],map_pow,map_zero,
    ite_eq_right (by decide),zero_mul,mul_zero,zero_add,zero_add,zero_add,zero_mul,zero_add,← pow_succ'] at hh
  exact hh

theorem arc_bracket (h : Limited 0 (q.light (path g) P)) :
    Limited 5 (q.light (path g) (jac P q.H)) := by
  obtain ⟨_,T,he,_⟩ := h
  have hv := q.light_H (path g)
  obtain ⟨⟨b,hb⟩,hd⟩ := q.speed g
  have hl : q.light (path g) = atPair (base K) (embed K (x K))⁻¹ (q.ordinate g) := by
    rw [light,probe,pow_one,ordinate]
  rw [hl] at he hv ⊢
  have ht := Differential.bracket (n := 0) (m := 1) reciprocal.1 hb reciprocal.2 hd he.symm
    (by rw [pow_one,hv] : embed K (q.lightH (path g)) = embed K (x K)^1 *
      atPair (base K) (embed K (x K))⁻¹ (q.ordinate g) q.H)
  refine ⟨_,localJac 0 1 T (q.lightH (path g)),?_,rfl⟩
  rw [Nat.cast_zero,Nat.cast_one] at ht
  rw [ht]
  have hn := sx_ne K
  field_simp
  ring

end Atlas

end J2.TwinFour
