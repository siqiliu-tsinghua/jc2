module

public import J2.Split360.Nine.Pole
public import J2.Residue.Denominator

/-! # The affine numerator and the local residue -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w e x₀ y₀ J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem limit (h : Expansion (expand K 1 f) (expand K 1 g) p n 100) (hg : g ≠ 0)
    (hf : f ≠ 0) (hw : X^7 ∣ p) :
    g.rootMultiplicity 0+7 ≤ f.rootMultiplicity 0+n := by
  obtain ⟨U,S,c,hc,hu,he,ht⟩ := h.data
  have hU : U ≠ 0 := fun h => hu (by rw [h,eval_zero])
  have hx := pow_ne_zero n (X_ne_zero (R := K))
  have hr := (expand_ne_zero (by decide : 0 < 1)).mpr hf
  have hd := (expand_ne_zero (by decide : 0 < 1)).mpr hg
  have hs : S ≠ 0 := by
    intro hh
    rw [hh,mul_zero] at he
    exact mul_ne_zero (mul_ne_zero hx hr) hU he
  have hj := xt_of_dvd hs ((dvd_sub_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hw (C c)) U)).mp
    ((pow_dvd_pow X (by decide : 7 ≤ 100)).trans ht))
  have he' := congrArg natTrailingDegree he
  rw [natTrailingDegree_mul (mul_ne_zero hx hr) hU,natTrailingDegree_mul hx hr,
    natTrailingDegree_X_pow,xt_zero hu,natTrailingDegree_mul hd hs,
    ← row_order_zero,← row_order_zero (expand K 1 g),order_ramify (by decide) hf,order_ramify (by decide) hg] at he'
  omega

def atFace (a : K) (n : ℕ) (P : Plane K) :=
  MvPolynomial.C a*reindex (mixed ↑(3:ℕ) ↑(1:ℕ)) (↑n) 1 P

theorem pole {p q : K} (h : Branch P Q H z 72 3 5 30 12 3 1 6 2 10)
    (hy : Top (axis 1) Q (↑(60:ℕ))) (hr : Fraction Q (y K^j*P^2) 60 A R)
    (hd : A*slice Q 60 ≠ 0) (hj : j ≤ 1)
    (hp : p ≠ 0) (hq : q ≠ 0)
    (hf : Face 3 5 6 2 12 (atFace p 18 P) (atFace q 30 Q) (GD.unitLeading (col H)) J) :
    (slice R 59 = 0 → AtIndex (atFace q 30 Q) (y K^j*atFace p 18 P^2) 60 100 7 0) ∧
    (slice R 59 ≠ 0 → (A*slice Q 60).rootMultiplicity 0+7 ≤
      (slice R 59).rootMultiplicity 0+(j*3+9)) := by
  unfold atFace at hf
  have ht : (slice (MvPolynomial.C q*reindex (mixed ↑(3:ℕ) ↑(1:ℕ)) (↑(5*6:ℕ)) 1 Q) 60).eval 0 = 1 := by
    rw [slice_border,hf.second,← (show ((GD.unitLeading (col H))^5).natDegree = 60 by
      rw [Polynomial.natDegree_pow,hf.degree]),Polynomial.coeff_natDegree,
        (hf.monic.pow 5).leadingCoeff]
  have hw := (bound_y K (mixed ↑(3:ℕ) ↑(1:ℕ))).pow j
  have hx := h.leading_left.bound.pow 2
  have hw' : Bound (mixed ↑(3:ℕ) ↑(1:ℕ)) (y K^j*P^2) (↑(j*3+36:ℕ)) := by
    rw [Nat.cast_add,Nat.cast_mul]
    exact hw.mul hx
  obtain ⟨T,W,hw₀,hh,he⟩ := hr.cover hy (by decide) (by decide : 0 < 1) h.leading_right.bound
    hw' hq (pow_ne_zero 2 hp) (by omega : j*3+36+3 = 5*6+(j*3+9))
    (by decide : 0 < 100) (ht.trans_ne one_ne_zero)
  rw [ht,map_one,one_mul] at hh
  have hy' := reindex_ypow K (mixed ↑(3:ℕ) ↑(1:ℕ)) j
  have heq : (↑(j*3+36:ℕ):ℤ) = j*mixed ↑(3:ℕ) ↑(1:ℕ) 1 + (↑(2:ℕ):ℤ)*↑(3*6:ℕ) := by
    rw [Nat.cast_add,Nat.cast_mul j]; rfl
  rw [heq,hw.reindex_mul hx,hy',h.leading_left.bound.reindex_pow,
    map_pow,mul_left_comm (MvPolynomial.C p^2),← mul_pow] at hw₀
  have hs := shape h hf
  have hw' : X^7 ∣ slice W 59 := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [slice_coeff]
    exact early hs (pow_ne_zero 3 h.root_ne) (by omega) hj ⟨_,_,hw₀,rfl⟩
  refine ⟨fun hn => ⟨_,_,hw₀,?_⟩,fun hn => limit he hd hn hw'⟩
  rw [← slice_coeff]
  by_contra hh'
  have hr' := (he.order ((expand_ne_zero (by decide : 0 < 1)).mpr hd) (by decide) hw' hh').1
  exact hr' (by rw [hn,map_zero])

end J2.Split360.Nine
