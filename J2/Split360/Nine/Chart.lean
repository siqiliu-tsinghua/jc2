module

public import J2.Split360.Nine.Series
public import J2.GD.Flux.Transport
public import J2.Residue.Finite

/-! # Root coefficients under a change of coordinates -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}

theorem plane_ext (h : ∀ i, coeffX P i=coeffX Q i) : P=Q := by
  apply slice_ext
  intro j
  ext i
  rw [slice_coeff,slice_coeff,← coeffX_coeff,← coeffX_coeff,h]

theorem top_high (P : Plane K) (hi : n < i) : coeffX (topY n P) i=0 := by
  ext j
  rw [coeffX_coeff,coeff_zero,entry,topY,P.as_sum,map_sum,MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro d _
  rw [reindex_monomial,MvPolynomial.coeff_monomial,wt_axis,ite_eq_right]
  rw [idx_eq_iff]
  omega

theorem top_center (h : Bound (axis 1) P ↑n) (z : K) :
    center z (topY n P)=topY n (translateX z P) := by
  apply plane_ext
  intro i
  rw [coeffX_center]
  rcases le_or_gt i n with hi|hi
  · rw [topRow h (by omega : i+(n-i)=n),topRow (h.translateX_y z) (by omega : i+(n-i)=n),
      slice_translateX]
  rw [top_high _ hi,top_high _ hi,zero_comp]

def warp (r s : K[X]) := subst (x K*vertical r) (vertical s)

theorem warp_vertical (r s p : K[X]) : warp r s (vertical p)=vertical (p.comp s) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,add_comp,map_add,hp,hq]
  | monomial i c =>
    simp [← C_mul_X_pow_eq_monomial,mul_comp,pow_comp,warp]

theorem coeff_warp (P : Plane K) (r s : K[X]) (i : ℕ) :
    coeffX (warp r s P) i = r^i*(coeffX P i).comp s := by
  induction i generalizing P with
  | zero =>
    rw [pow_zero,one_mul,coeffX_zero,coeffX_zero,warp]
    have hb := border_subst P (vertical s)
    rw [border_vertical] at hb
    rw [← hb]
    clear hb
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp,hq]
    | mul_X f i h => fin_cases i <;> simp [h,show MvPolynomial.X (0:Fin 2) = x K from rfl,
        show MvPolynomial.X (1:Fin 2) = y K from rfl]
  | succ i ih =>
    obtain ⟨U,hu⟩ := x_dvd (show border (P-vertical (border P)) = 0 by simp)
    have he := sub_eq_iff_eq_add'.mp hu
    rw [he,map_add,warp_vertical,map_mul,show warp r s (x K) = x K*vertical r from subst_x _ _,
      coeffX_add,coeffX_add,coeffX_vertical,coeffX_vertical,ite_eq_right (by omega),
      ite_eq_right (by omega),zero_add,zero_add,mul_assoc,← pow_one (x K),add_comm i,coeffX_pad,
      coeffX_pad,coeffX_vertical_mul,ih,pow_add,pow_one,mul_assoc]

theorem top_zoom (hp : Bound (axis 1) P ↑n) (hq : Bound (axis 1) Q ↑n)
    (h : zoom 1 2 P=x K^n*Q) :
    warp 1 (X^2) (topY n P)=warp X X (topY n Q) := by
  apply plane_ext
  intro i
  rw [coeff_warp,coeff_warp,one_pow,one_mul,comp_X]
  rcases le_or_gt i n with hi|hi
  · have he := congrArg (fun T => slice T (n-i)) h
    rw [slice_zoom,one_mul,slice_x_pow_mul,show n=(n-i)+i by omega,pow_add] at he
    apply mul_left_cancel₀ (pow_ne_zero (n-i) X_ne_zero)
    rw [topRow hp (by omega : i+(n-i)=n),topRow hq (by omega : i+(n-i)=n),
      ← expand_eq_comp_X_pow,← mul_assoc]
    simpa [Nat.sub_add_cancel hi] using he
  rw [top_high _ hi,top_high _ hi,zero_comp,mul_zero]

theorem root_zoom (hp : Bound (axis 1) P ↑n) (hq : Bound (axis 1) Q ↑n)
    (h : zoom 1 2 P=x K^n*Q) (m i : ℕ) :
    expand K 2 (coeffX (root m (topY n P) 18) i)=X^i*coeffX (root m (topY n Q) 18) i := by
  have he := congrArg (fun T => coeffX (root m T 18) i) (top_zoom hp hq h)
  rw [← root_map,← root_map,coeff_warp,coeff_warp,one_pow,one_mul,comp_X] at he
  rw [expand_eq_comp_X_pow,he]

end J2.Split360.Nine
