module

public import J2.Split360.Nine.AngleRows
public import J2.Univariate.Reverse

/-! # The reflected first two rows and their angular deviation -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}

theorem reflect_short (h : p.natDegree ≤ n) : (p.reflect n).natDegree ≤ n :=
  natDegree_reflect_le.trans (max_le le_rfl h)

theorem top_slice (h : Bound (axis 1) P ↑n) (i : ℕ) :
    slice (topY n P) i=(coeffX P i).reflect n := by
  ext j
  rcases le_or_gt j n with hj|hj
  · rw [slice_coeff,← coeffX_coeff,topRow h (by omega : j+(n-j)=n),
      coeff_reflect,revAt_le hj,coeffX_coeff,slice_coeff]
  rw [slice_coeff,← coeffX_coeff,top_high _ hj,coeff_zero,
    coeff_eq_zero_of_natDegree_lt ((reflect_short (h.horizontal_degree i)).trans_lt hj)]

theorem reflect_eval (hb : b ≠ 0) (hp : p.natDegree ≤ n) :
    (p.reflect n).eval b⁻¹*b^n=p.eval b := by
  let _ := invertibleOfNonzero hb
  simpa only [eval₂_id,invOf_eq_inv] using eval₂_reflect_mul_pow (RingHom.id K) b n p hp

theorem line_reverse (b : K) : (line b).reverse=quad b := by
  rw [Polynomial.reverse,line_degree,line,show 2=1+1 by decide,
    Polynomial.reflect_mul _ _ (natDegree_X_sub_C b).le (natDegree_X_add_C b).le,
    reflect_sub,reflect_add,reflect_one_X,reflect_C,quad,map_pow]
  ring

theorem reflect_line (hf : f.natDegree ≤ k) (he : j*2+k=n) :
    Polynomial.reflect n (line b^j*f)=quad b^j*f.reflect k := by
  have hd : (line b^j).natDegree=j*2 := by rw [natDegree_pow,line_degree]
  rw [← he,Polynomial.reflect_mul _ _ hd.le hf,← hd,← Polynomial.reverse,
    reverse_pow,line_reverse]

theorem Angle.base (h : Angle P b) : slice (topY 30 P) 0=quad b^15 := by
  rw [top_slice h.monic.bound,coeffX_zero,h.front,← line,
    show 30=(line b^15).natDegree by rw [natDegree_pow,line_degree],← Polynomial.reverse,
    reverse_pow,line_reverse]

theorem Angle.reversed [CharZero K] (h : Angle P b) :
    ∃ p q : K[X], slice (topY 30 P) 1=quad b^12*p ∧ p.natDegree ≤ 6 ∧
      slice (topY 30 P) 2=quad b^9*q ∧ q.natDegree ≤ 12 ∧
      3*q.eval b⁻¹ ≠ p.eval b⁻¹^2 := by
  obtain ⟨p,hp,p₁,h₁,p₂,h₂,he⟩ := h.rows
  refine ⟨p.reflect 6,hp.reflect 12,?_,reflect_short h₁,?_,reflect_short h₂,?_⟩
  · rw [top_slice h.monic.bound,p₁,reflect_line (j:=12) (n:=30) h₁ rfl]
  · rw [top_slice h.monic.bound,p₂,reflect_line (j:=9) (n:=30) h₂ rfl]
  intro hn
  apply he
  rw [← reflect_eval h.nz h₁,← reflect_eval h.nz h₂]
  linear_combination b^12*hn

end J2.Split360.Nine
