module

public import J2.TwoFiftyFive.Nine.Quiet

/-! # Simultaneous polynomial representatives for the four directed moments -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Nine
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q R T U : Plane K} {f g D : Polynomial K} {a J : K}
    {e i j m n : ℕ}
open TwoHundred.Seven (light)
open TwoTen.Ten (cross)

abbrev pole (B : K) := y K-C B

theorem cross_bound (h : Bound (axis 0) T m) (n : ℕ) :
    Bound (axis 1) (cross n T) m := by
  intro t ht
  obtain ⟨d,hd,rfl⟩ := reindex_hit ht
  rw [wt_axis,idx_right]
  simpa only [wt_axis] using h _ hd

theorem ExchangeData.unit (h : ExchangeData e P T a D)
    (hf : border P = f^e) (hm : f.Monic) (hd : f.natDegree = 25) :
    (slice (cross (↑(5*e:ℕ)) T) (12*e)).eval 0 = 1 := by
  have he := congrArg border h.pull_eq
  rw [map_mul,map_pow,border_y,border_lift,map_mul,map_pow,border_delta,border_pull,
    one_pow,one_mul,hf,← Polynomial.expand_eq_comp_X_pow] at he
  have ht := congrArg (fun p => Polynomial.coeff p (12*e*2+e)) he
  rw [Polynomial.coeff_X_pow_mul,Polynomial.coeff_expand_mul (by decide)] at ht
  rw [slice_border,ht,show 12*e*2+e = (f^e).natDegree by rw [Polynomial.natDegree_pow,hd]; omega]
  exact (hm.pow _).coeff_natDegree

theorem pole_bound (a : K) : Bound (axis 1) (pole a) 1 :=
  (bound_y _ _).sub ((bound_C _ _).mono (by decide))

variable {W : Plane K}

theorem from_old (ht : ExchangeData 2 P T a D) (hu : ExchangeData 3 Q U a D)
    (hw : x K^m ∣ angle D a^n*Q-P*W) :
    x K^m ∣ y K*lift D (Nine.pole (a^2)^n*cross 15 U) -
      lift D (cross 10 T)*(delta D^2*pull W) := by
  obtain ⟨V,hv⟩ := hw
  have h₁ : y K^2*lift D (cross 10 T) = delta D^4*pull P := ht.pull_eq
  have h₂ : y K^3*lift D (cross 15 U) = delta D^6*pull Q := hu.pull_eq
  have h₃ := congrArg pull hv
  rw [map_sub,map_mul,map_pow,angle_pull,map_mul,map_mul,map_pow pull,
    show pull (x K) = x K*y K from subst_x _ _,mul_pow] at h₃
  apply x_pow_cancel (P := y K^2) (by simp)
  refine ⟨delta D^6*y K^m*pull V,?_⟩
  rw [map_mul,map_pow,pole]
  linear_combination -delta D^2*pull W*h₁ + lift D (y K-C (a^2))^n*h₂ + delta D^6*h₃

theorem Sheet.clear [CharZero K] [IsAlgClosed K] (h : Sheet P Q R f g a J)
    (ht : ExchangeData 2 P T a D) (hu : ExchangeData 3 Q U a D) (hj : j ≤ 3) :
    ∃ W : Plane K, Moment.Box W (6+j) (15+2*j) ∧
    x K^(7+j) ∣ Nine.pole (a^2)^(3+2*j)*cross 15 U-cross 10 T*W := by
  obtain ⟨V,hv⟩ := h.old_clear hj D
  have hp : Bound (axis 1) (cross 10 T) 24 := cross_bound ht.box.left 10
  have hq : Bound (axis 1) (cross 15 U) 36 := cross_bound hu.box.left 15
  have hx : (slice (cross 10 T) 24).eval 0 = 1 := ht.unit h.first h.monic h.degree
  obtain ⟨W,hb,hw⟩ := descend_clear (m := 24) (d := 15+2*j) (by decide)
    hp hx ((((pole_bound _).pow _).mul hq).mono (by omega)) (from_old ht hu hv)
  rw [show 7+j-1 = 6+j by omega] at hb
  exact ⟨W,hb,hw⟩

end J2.TwoFiftyFive.Nine
