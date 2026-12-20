module

public import J2.TriplePair392.Jac
public import J2.TriplePair392.Far
public import J2.Coefficients.Cone

/-! # Two normalized rows with degree and divisibility bounds -/

@[expose] public section
noncomputable section
namespace J2.TriplePair392
open MvPolynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α γ : K} {e i j k l m n r : ℕ}

open Twisted

structure Shape (P : Plane K) (e : ℕ) : Prop where
  high : ∀ i, (coeffX P i).natDegree ≤ e*4+i
  top : coeffX P (e*2) = quad K^(e*3)
  dvd : ∀ i, quad K^(low e i) ∣ coeffX P i
  bound : Bound (axis 0) P (↑(e*2:ℕ))

structure System (P Q : Plane K) (f : Polynomial K) (a b c : K) : Prop where
  left : Shape P 5
  right : Shape Q 7
  deg : f.natDegree ≤ 2
  an : a ≠ 0
  bn : b ≠ 0
  eqn : op P Q = source f a b c

theorem Raw.normalize (h : Raw P e) (hh : Bound (dir (-1) 1) (raise (e*2) f P) (↑(e*4:ℕ))) :
    ∃ u : K, u ≠ 0 ∧ Shape (C u * raise (e*2) f P) e := by
  obtain ⟨u,hu,hu'⟩ := h.lead
  have he (i : ℕ) : coeffX (C u⁻¹ * raise (e*2) f P) i =
      Polynomial.C u⁻¹ * coeffX (raise (e*2) f P) i := by
    rw [← vertical_C,coeffX_vertical_mul]
  refine ⟨u⁻¹,inv_ne_zero hu,?_,?_,?_,?_⟩
  · intro i
    exact (hh.C_mul _).coeffX_le (by decide) (by omega)
  · rw [he,raise_top,hu',← mul_assoc,← map_mul,inv_mul_cancel₀ hu,map_one,one_mul]
  · intro i
    rw [he]
    exact dvd_mul_of_dvd_right (h.dvd_raise _ _) _
  · apply bound_of_coeffX
    intro i hi
    rw [he,raise_zero _ _ (by omega),mul_zero]

open Polynomial in
theorem shift_degree (t c d b : K) : (shift t c d b).natDegree ≤ 2 := by
  unfold shift
  apply natDegree_sub_le_of_le (m := 2) (n := 2)
  · exact natDegree_mul_le.trans (by rw [natDegree_C,quad_degree])
  · apply natDegree_add_le_of_le (m := 2) (n := 2)
    · exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X]; decide)
    · rw [natDegree_C]; decide

theorem system [CharZero K] [IsAlgClosed K] (h : Sixfold392.Input 5 P Q a c d J) :
    ∃ U V f u v w, System (K := K) U V f u v w := by
  obtain ⟨t,u,v,hu,h₁,h₂,h₃,h₄⟩ := profile h.chart
  let w := (u+v)/2
  let r := β a ((u-v)/2)
  have hr : r ≠ 0 := by simp [r,β,h.an,sub_ne_zero.mpr hu]
  obtain ⟨z,U,V,L,hL⟩ := Sixfold.Last.prepare a t w c d 0
  let f := shift t c (Sixfold.Last.tail a t w c d) r⁻¹
  have hP := from_sides h.left h.an (by decide) h₁ h₃ hu
  have hQ := from_sides h.right h.an (by decide) h₂ h₄ hu
  obtain ⟨s,hs,hS⟩ := hP.normalize (cap hL h.left hr hP)
  obtain ⟨l,hl,hT⟩ := hQ.normalize (cap hL h.right hr hQ)
  obtain ⟨A,B,D,hA,hB,he⟩ := quadratic h t w r hr
  exact ⟨_,_,_,_,_,_,hS,hT,shift_degree _ _ _ _,
    mul_ne_zero (mul_ne_zero hs hl) (neg_ne_zero.mpr hA),
    mul_ne_zero (mul_ne_zero hs hl) (neg_ne_zero.mpr hB),
    op_scale (op_raise hP.bound hQ.bound he f) s l⟩

end J2.TriplePair392
