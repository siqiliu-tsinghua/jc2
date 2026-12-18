module

public import J2.Seven360.Double.Translation

/-! # Common denominator under the central weight change -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Double

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}


open RationalMinors

omit [CharZero K] [IsAlgClosed K] in
theorem transport {a b t : ℤ} (p : Change a b t A B)
    (ha : a ≠ 0) (he : (i:ℤ)*a+j = t) : B.coeff j = A.coeff i := by
  have h₀ := p.bound.dir_entry (i := i) (j := 0) (u := j) ha (by simpa using he)
  rwa [p.plane,← slice_coeff,← slice_coeff,slice_along,slice_along,ite_eq_left rfl,ite_eq_left rfl] at h₀

omit [CharZero K] [IsAlgClosed K] in
theorem power_shift {t : ℤ} (p : Change (-1) 4 t A B) (he : (i:ℤ)+t = j) :
    X^i*B = X^j*A := by
  ext k
  rw [coeff_X_pow_mul',coeff_X_pow_mul']
  split
  next h₀ =>
    split
    next h₁ => exact transport p (by decide) (by omega)
    next h₁ =>
      by_contra hn
      obtain ⟨l,hl,_⟩ := p.back hn
      omega
  next h₀ =>
    split
    next h₁ =>
      symm
      by_contra hn
      obtain ⟨l,hl,_⟩ := p.hit (by decide) hn
      omega
    rfl

omit [CharZero K] [IsAlgClosed K] in
theorem ratio_shift {t : ℤ} (p : Change (-1) 4 t A B)
    (q : Change (-1) 4 (t+12-8+4+j*4) D E) : E*A = X^(8+4*j)*D*B := by
  have hp := power_shift p (i := (-t).toNat) (j := t.toNat) (by omega)
  have hq := power_shift q (i := (-t).toNat) (j := t.toNat+(8+4*j)) (by omega)
  rw [pow_add] at hq
  apply mul_left_cancel₀ (pow_ne_zero (-t).toNat (X_ne_zero (R := K)))
  linear_combination A*hq-X^(8+4*j)*D*hp

variable {p u : K} {L₁ : ℕ → K[X]}

omit [CharZero K] [IsAlgClosed K] in
theorem unscale (p₀ : Rows P Q 40 6 A L') (h₁ : p ≠ 0)
    (hp : Bound (dir (-1) 4) (MvPolynomial.C p*P) 8)
    (hq : Bound (dir (-1) 4) (MvPolynomial.C u*Q) 12)
    (ha : A ≠ 0) (ht : (slice P 40).natDegree = 200) :
    let U := reindex (dir (-1) 4) 8 1 (MvPolynomial.C p*P)
    let V := reindex (dir (-1) 4) 12 1 (MvPolynomial.C u*Q)
    (slice U 40).natDegree = 48 ∧ ∃ B L, B ≠ 0 ∧ Rows U V 40 6 B L ∧
      ∀ j ≤ 12, L j*(A*slice P 40) =
        C (u/p)*X^(8+4*j)*L' j*(B*slice U 40) := by
  intro U V
  have hn : slice P 40 ≠ 0 := fun h => by simp [h] at ht
  have hn' := mul_ne_zero (C_ne_zero.mpr h₁) hn
  have he := power_shift (RationalMinors.row hp 40) (i := 152) (j := 0) (by decide)
  rw [pow_zero,one_mul,slice_scale] at he
  change X^152*slice U 40 = C p*slice P 40 at he
  have hu : slice U 40 ≠ 0 := fun h => hn' (he.symm.trans (by rw [h,mul_zero]))
  have hd := congrArg natDegree he
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hu,natDegree_X_pow,
    natDegree_C_mul h₁,ht] at hd
  obtain ⟨t,B,L,g,hd',hl⟩ := (scale_rows (b := u) p₀ h₁).change (by decide) hp hq
  have hd₀ : A*slice (MvPolynomial.C p*P) 40 ≠ 0 := by rw [slice_scale];exact mul_ne_zero ha hn'
  have hl₀ := lowest hd₀ 0
  rw [map_zero,add_zero,comp_X] at hl₀
  obtain ⟨hnB,_⟩ := hd'.trailing (by decide) hl₀.1 hl₀.2
  refine ⟨by omega,B,L,left_ne_zero_of_mul hnB,g,fun j hj => ?_⟩
  have hh := ratio_shift hd' (hl j hj)
  rw [slice_scale] at hh
  have hc : C p*C (u/p) = C u := by rw [← map_mul,mul_div_cancel₀ _ h₁]
  apply mul_left_cancel₀ (C_ne_zero.mpr h₁)
  change L j*(A*(C p*slice P 40)) = X^(8+4*j)*(C u*L' j)*(B*slice U 40) at hh
  linear_combination hh-X^(8+4*j)*L' j*(B*slice U 40)*hc

end Double

end J2.Seven360
