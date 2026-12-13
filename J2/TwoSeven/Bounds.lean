module

public import J2.TwoSeven.Charts

/-! # Support bounds supplied by the two finite centers -/

@[expose] public section
noncomputable section
namespace J2.TwoSeven
open MvPolynomial TwoRoots

variable {K : Type*} [Field K] {U P : Plane K} {t z a b : K} {e : ℕ}
  {B : Polynomial K} {k : ℤ}

theorem one_top (w : Weight) : Top w (1 : Plane K) 0 :=
  top_of_homogeneous (isWeightedHomogeneous_one K w) one_ne_zero

theorem x_top (w : Weight) : Top w (x K) (w 0) :=
  top_of_homogeneous (isWeightedHomogeneous_X K w 0) (X_ne_zero _)

theorem line_low : Top (inward 1 2) (line K) 0 := by
  have hx := bound_x K (inward 1 2)
  refine ⟨(hx.mono (by decide)).sub (one_top _).bound,?_⟩
  rw [line,map_sub,hx.face_zero (by decide : inward 1 2 0 < 0),zero_sub]
  exact neg_ne_zero.mpr (one_top _).ne

theorem line_high (hk : 0 < k) : Top (dir k 1) (line K) k := by
  have hu := one_top (K := K) (dir k 1)
  refine ⟨(bound_x K _).sub (hu.bound.mono hk.le),?_⟩
  rw [line,map_sub,hu.bound.face_zero hk,sub_zero]
  exact (x_top _).ne

theorem offset_low (hb : t^4*B.eval 0 = z) : Bound (inward 1 2) (offset t z B) (-1) := by
  intro m hm
  rw [wt_inward]
  by_contra! hh
  have he : m = idx 0 0 := by
    rw [← idx_eta m,show m 0 = 0 by omega,show m 1 = 0 by omega]
  rw [he,mem_support_iff,← border_coeff,offset_border hb,Polynomial.coeff_C_mul,
    Polynomial.coeff_X_zero,mul_zero] at hm
  exact hm rfl

theorem EndData.low (h : EndData P e z b) (ht : t ≠ 0) (hb : t^4*B.eval 0 = z)
    (he : embed K U = pull t B e P) : Bound (inward 1 2) U (-↑(7*e:ℕ)) := by
  apply RatBound.poly
  rw [he,h.left ht]
  have hl := line_low (K := K)
  have hx : RatBound (inward 1 2) (first t) (-2) := by
    rw [first]
    change RatBound _ (embed K (C t) * embed K (x K) / embed K (line K)) _
    rw [← map_mul]
    exact (RatBound.of_poly ((bound_x K _).C_mul _)).div hl
  have hy := (RatBound.of_poly (offset_low hb)).div (hl.pow 4)
  rw [map_pow] at hy
  have hf := RatBound.of_poly (hl.bound.mul (bound_C _ t⁻¹))
  exact ((hf.pow (4*e)).mul (RatBound.subst h.after hx (hy.mono (by decide)))).mono (by simp)

theorem remote_high (hk : 0 < k) (hb : (B-Polynomial.C a*Polynomial.X^8).natDegree ≤ 7)
    (hz : t^4*a = z) : Bound (dir k 1) (remote t z B) (7*k+1) := by
  have hx : Bound (dir k 1) (x K) k := bound_x _ _
  have hl := (line_high (K := K) hk).bound
  have hy : Bound (dir k 1) (y K) 1 := bound_y _ _
  have hd : Bound (dir k 1) (along (B-Polynomial.C a*Polynomial.X^8)) (7*k) := by
    intro d hm
    have hv := along_degree hb 0 d hm
    rw [wt_dir,mul_one,mul_zero,add_zero] at hv
    have hw := along_bound _ d hm
    rw [wt_axis] at hw
    rw [wt_dir,show d 1 = 0 by omega]
    simpa using mul_le_mul_of_nonneg_right hv hk.le
  have hr : remote t z B = C t^4*(along (B-Polynomial.C a*Polynomial.X^8)+line K^7*y K) +
      C z * (x K^4*((x K+line K)*(x K^2+line K^2))) := by
    rw [remote,num,map_sub,map_mul,map_pow,along_X,along_C,← hz,map_mul,map_pow,line]
    ring
  rw [hr,← map_pow]
  exact (((hd.mono (by omega)).add (((hl.pow 7).mul hy).mono (by omega))).C_mul _).add
    ((((hx.pow 4).mul ((hx.add hl).mul ((hx.pow 2).add (hl.pow 2)))).C_mul _).mono (by omega))

theorem EndData.high (h : EndData (translateX t P) e z b) (ht : t ≠ 0)
    (hb : (B-Polynomial.C a*Polynomial.X^8).natDegree ≤ 7) (hz : t^4*a = z)
    (he : embed K U = pull t B e P) (hk : 0 < k) {d : ℤ}
    (hv : Bound (dir (-k) (1-k)) (shifted e z (translateX t P)) d) :
    Bound (dir k 1) U (↑(4*e:ℕ)*(k+k)+d) := by
  apply RatBound.poly
  rw [he,h.right ht]
  have hl := line_high (K := K) hk
  have hx : Top (dir k 1) (x K) k := x_top _
  have hp : RatBound (dir k 1) (base K t/L K) (-k) :=
    ((RatBound.of_poly (bound_C _ t)).div hl).mono (by omega)
  have hq := (RatBound.of_poly (remote_high hk hb hz)).div ((hl.mul hx).pow 4)
  rw [map_pow] at hq
  have hf := RatBound.of_poly ((hl.bound.mul (bound_C _ t⁻¹)).mul hx.bound)
  exact ((hf.pow (4*e)).mul (RatBound.subst hv hp (hq.mono (by simp; omega)))).mono (by simp)

theorem EndData.upper (h : EndData (translateX t P) e z b) (ht : t ≠ 0)
    (hb : (B-Polynomial.C a*Polynomial.X^8).natDegree ≤ 7) (hz : t^4*a = z)
    (he : embed K U = pull t B e P) :
    Bound (dir 1 1) U (↑(8*e:ℕ)) ∧ Bound (dir 2 1) U (↑(9*e:ℕ)) := by
  constructor
  · have hv : Bound (dir (-1) (1-1)) (shifted e z (translateX t P)) 0 := by
      intro d _
      rw [wt_dir]
      omega
    exact (h.high ht hb hz he (by decide : (0:ℤ) < 1) hv).mono (by omega)
  · exact (h.high ht hb hz he (by decide : (0:ℤ) < 2) h.after).mono (by omega)

end J2.TwoSeven
