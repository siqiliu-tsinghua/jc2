module

public import J2.Variation.Normalize
public import J2.Coefficients.Cone

/-! # A polynomial vector field for all radial variations of a constant terminal bracket -/

@[expose] public section
noncomputable section
namespace J2.Variation
open Polynomial Residue Cluster

variable {K : Type*} [Field K] {P Q U V W R T : Plane K}
    {f g p q e h : K[X]} {a c d J z : K} {i j n m l k : ℕ}

open MvPolynomial

def diff (P : Plane K) := x K*pderiv 0 P

def horizontal (J : K) (P Q : Plane K) :=
  MvPolynomial.C J⁻¹*(6*P*diff Q-8*diff P*Q)

def verticalPart (J : K) (P Q : Plane K) :=
  MvPolynomial.C J⁻¹*(diff P*pderiv 1 Q-pderiv 1 P*diff Q)

@[simp] theorem diff_zero (P : Plane K) : border (diff P) = 0 := by simp [diff]

@[simp] theorem horizontal_zero (J : K) (P Q : Plane K) : border (horizontal J P Q) = 0 := by
  simp [horizontal]

@[simp] theorem vertical_zero (J : K) (P Q : Plane K) : border (verticalPart J P Q) = 0 := by
  simp [verticalPart]

theorem diff_coeff (P : Plane K) (i : ℕ) : coeffX (diff P) i = i*coeffX P i := by
  have hh := coeffX_radial 0 i P
  rw [radial,Int.cast_zero,zero_mul,Int.cast_zero,zero_sub,zero_sub] at hh
  have ht : coeffX (-(diff P)) i = -(coeffX (diff P) i) := by
    rw [← zero_sub (diff P),coeffX_sub,show coeffX (0:Plane K) i = 0 by simp [coeffX,slice],zero_sub]
  rw [show -(x K*pderiv 0 P) = -diff P from rfl,ht,neg_mul,neg_inj] at hh
  exact hh

theorem diff_bound {w : Weight} {b : ℤ} (h : Bound w P b) : Bound w (diff P) b := by
  apply ((bound_x _ _).mul (h.partial 0)).mono
  omega

/-- The actual radial deformation is represented by a polynomial vector field
with divergence zero for the area form of weight fourteen. -/
structure FieldEq (P D B : Plane K) : Prop where
  d0 : border D = 0
  b0 : border B = 0
  flow : diff P = D*pderiv 1 P+B*J2.radial 6 P
  area : pderiv 1 D+J2.radial 14 B = 0

theorem field (hj : localJac 6 8 P Q = MvPolynomial.C J) (hn : J ≠ 0) :
    FieldEq P (horizontal J P Q) (verticalPart J P Q) := by
  have hm : MvPolynomial.C J⁻¹*localJac 6 8 P Q = 1 := by
    rw [hj,← map_mul,inv_mul_cancel₀ hn,map_one]
  refine ⟨by simp,by simp,?_,?_⟩
  · norm_num [localJac,J2.radial,horizontal,verticalPart,diff] at hm ⊢
    linear_combination -x K*pderiv 0 P*hm
  have hd := congrArg (pderiv 0) hj
  have hz (i : Fin 2) (n : ℕ) : pderiv i (n:Plane K) = 0 := by
    rw [← map_natCast (MvPolynomial.C : K →+* Plane K),pderiv_C]
  norm_num [diff,horizontal,verticalPart,J2.radial,localJac,pderiv_mul,x,
    show ∀ i : Fin 2, pderiv i (6:Plane K) = 0 from fun i => hz i 6,
    show ∀ i : Fin 2, pderiv i (8:Plane K) = 0 from fun i => hz i 8] at hd ⊢
  rw [pderiv_comm 1 0 P,pderiv_comm 1 0 Q]
  linear_combination MvPolynomial.C J⁻¹*x K*hd

theorem horizontal_difference (J : K) (P Q : Plane K) :
    Q^2*horizontal J P Q = MvPolynomial.C J⁻¹*
      (2*P*diff (Q^3-P^4)-8*diff P*(Q^3-P^4)) := by
  rw [horizontal,diff,diff,diff,map_sub,pderiv_pow,pderiv_pow]
  norm_num
  ring

abbrev width := dir (-1) 1

theorem horizontal_bound (J : K) (hp : Bound width P 12) (hq : Top width Q 16)
    (hd : Bound width (Q^3-P^4) 36) :
    Bound width (horizontal J P Q) 16 := by
  have hb : Bound width (Q^2*horizontal J P Q) 48 := by
    rw [horizontal_difference,← map_ofNat (MvPolynomial.C : K →+* Plane K),
      ← map_ofNat (MvPolynomial.C : K →+* Plane K)]
    exact (((hp.C_mul _).mul (diff_bound hd)).sub (((diff_bound hp).C_mul _).mul hd)).C_mul _
  by_cases hn : horizontal J P Q = 0
  · rw [hn]; exact bound_zero _ _
  obtain ⟨n,ht⟩ := top_exists width hn
  have := ((hq.pow 2).mul ht).le hb
  exact ht.bound.mono (by norm_num at this; omega)

end J2.Variation
