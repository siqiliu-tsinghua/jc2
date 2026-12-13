module

public import J2.Transfer.Division
public import J2.Moment.Residue
public import J2.Coefficients.Horizontal

/-! # Comparison with the truncated quotient of the two columns -/

@[expose] public section
noncomputable section
namespace J2.QuadraticChart
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q T A U V : Plane K} {c : K}

theorem short_quotient (hq : Bound (dir 2 1) Q 60)
    (he : (border Q).coeff 60 = 1)
    (ht : Bound (dir 2 1) (delta c*P^2-Q*T) 66)
    (hd : x K^6 ∣ y K^6*P^2-Q*A) :
    entry (delta c*A-y K^6*T) 4 5 = 0 := by
  obtain ⟨L,M,hL,hb⟩ := cut_x (delta c*A-y K^6*T) 6
  have hu : Bound (dir 2 1) (y K^6*(delta c*P^2-Q*T)) 72 :=
    (((bound_y _ _).pow _).mul ht).mono (by decide)
  have hx : x K^6 ∣ y K^6*(delta c*P^2-Q*T)-Q*L := by
    obtain ⟨W,hW⟩ := hd
    refine ⟨delta c*W+Q*M,?_⟩
    linear_combination delta c*hW+Q*hL
  have hv := Moment.bound hq hu (k := 60) (by rw [wt_dir,idx_left,idx_right]; decide)
    (he.trans_ne one_ne_zero) hb hx
  rw [hL,entry_add,entry_x_pow_mul (by decide),add_zero]
  by_contra hn
  have := hv _ (mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right] at this
  omega

theorem third_zero (hq : Bound (dir 2 1) Q 60) (he : (border Q).coeff 60 = 1)
    (hp : P = lift c U) (hu : Bound (dir 1 1) U 18)
    (hq' : Q = lift c V) (hv : Bound (dir 1 1) V 30)
    (hw : Bound (inward 2 5) A (-26)) (hd : x K^6 ∣ y K^6*P^2-Q*A) :
    entry A 4 3 = 0 := by
  subst P Q
  obtain ⟨T,ht⟩ := approx_square hu hv he
  have hz := short_quotient hq he ht hd
  have ha : entry A 3 5 = 0 := by
    by_contra hn
    have := hw _ (mem_support_iff.mpr hn)
    rw [wt_inward,idx_left,idx_right] at this
    omega
  have hy : slice (y K^6*T) 5 = 0 := by
    rw [pow_succ,mul_assoc,Moment.slice_y _ 5 0,← pow_one (y K),slice_mul]
    rw [Finset.range_one,Finset.sum_singleton,slice_y_pow,ite_eq_right (by decide),zero_mul]
  rw [delta,sub_mul,entry_sub,entry_sub,mul_assoc,entry_scale,← slice_coeff,
    Moment.slice_y _ 2 3,slice_coeff,← slice_coeff (x K*A) 4 5,slice_x_mul,Polynomial.coeff_X_mul,
    slice_coeff,ha,mul_zero,sub_zero,← slice_coeff _ 4 5,hy,Polynomial.coeff_zero,sub_zero] at hz
  exact hz

end J2.QuadraticChart
