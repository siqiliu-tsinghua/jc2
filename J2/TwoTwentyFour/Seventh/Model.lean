module

public import J2.TwoTwentyFour.Seventh.Center

/-! # Integral scaling of the sextic and the triangular Jacobian equations -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFour.Seventh
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {a : K} {h b u v : Polynomial K}

/-- Scale the quadratic coefficient by four and the remainder by six
so that all the positive powers in the long division have integral coefficients. -/
def form (h b u v : Polynomial K) := sextic (4*h) (6*b) (6*u) (6*v)

structure Degrees (h b u v : Polynomial K) : Prop where
  dh : h.natDegree = 4
  db : b.natDegree ≤ 1
  du : u.natDegree ≤ 3
  dv : v.natDegree ≤ 5
  origin : ∃ m : Polynomial K, m.natDegree = 2 ∧ (4*h+m^2).natDegree ≤ 1 ∧
    (v+m*u).natDegree ≤ 3

structure Model (Q : Plane K) (h b u v : Polynomial K) (a : K) : Prop where
  right : MonicY Q 8
  source : TopSource (form h b u v) Q a

theorem scale_poly {c : K} (hc : c ≠ 0) (p : Polynomial K) :
    ∃ q : Polynomial K, q.natDegree = p.natDegree ∧ p = C c*q :=
  ⟨C c⁻¹*p,natDegree_C_mul (inv_ne_zero hc),by rw [← mul_assoc,← map_mul,
    mul_inv_cancel₀ hc,map_one,one_mul]⟩

theorem model [CharZero K] (g : Centered P Q h b u v) :
    ∃ (h b u v : Polynomial K) (a : K), a ≠ 0 ∧ Degrees h b u v ∧ Model Q h b u v a := by
  obtain ⟨m,hm,hc,ht⟩ := g.geometry
  obtain ⟨H,hH,eH⟩ := scale_poly (by norm_num : (4:K) ≠ 0) h
  obtain ⟨B,hB,eB⟩ := scale_poly (by norm_num : (6:K) ≠ 0) b
  obtain ⟨U,hU,eU⟩ := scale_poly (by norm_num : (6:K) ≠ 0) u
  obtain ⟨V,hV,eV⟩ := scale_poly (by norm_num : (6:K) ≠ 0) v
  obtain ⟨a,ha,hh⟩ := g.source
  rw [eU,eV,mul_left_comm m,← mul_add,natDegree_C_mul (by norm_num : (6:K) ≠ 0)] at ht
  simp only [map_ofNat] at eH eB eU eV
  refine ⟨H,B,U,V,a,ha,⟨hH.trans g.dh,hB.trans_le g.db,hU.trans_le g.dd,hV.trans_le g.de,
    m,hm,by rwa [← eH],ht⟩,g.monic,?_⟩
  rwa [form,← eH,← eB,← eU,← eV,← g.form]

def p (h b u v : Polynomial K) : ℕ → Polynomial K
  | 0 => 64*h^3 + 24*h*b + 6*v
  | 1 => 6*u
  | 2 => 48*h^2 + 6*b
  | 4 => 12*h
  | 6 => 1
  | _ => 0

theorem row (h b u v : Polynomial K) (i : ℕ) :
    slice (form h b u v) i = p h b u v i := by
  have e : form h b u v = y K^6+along (12*h)*y K^4+along (48*h^2+6*b)*y K^2+
      along (6*u)*y K^1+along (64*h^3+24*h*b+6*v) := by
    simp only [form,sextic,map_add,map_mul,map_pow,map_ofNat]
    ring
  rw [e]
  simp only [slice_add,slice_y_pow,slice_along_term,slice_along]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | i+7 => simp [p]

theorem bracket (h b u v : Polynomial K) (Q : Plane K) (i : ℕ) :
    slice (jac (form h b u v) Q) i =
      ∑ j ∈ Finset.range (i+1),
        (derivative (p h b u v j) * ((↑(i-j:ℕ)+1:Polynomial K)*slice Q (i-j+1)) -
        ((j+1:Polynomial K)*p h b u v (j+1))*derivative (slice Q (i-j))) := by
  simp only [jac,slice_sub,slice_mul,slice_dx,slice_dy,row,Finset.sum_sub_distrib]

theorem Model.zero (g : Model Q h b u v a) (i : ℕ) (hi : 2 < i) :
    ∑ j ∈ Finset.range (i+1),
      (derivative (p h b u v j) * ((↑(i-j:ℕ)+1:Polynomial K)*slice Q (i-j+1)) -
       ((j+1:Polynomial K)*p h b u v (j+1))*derivative (slice Q (i-j))) = 0 := by
  rw [← bracket,g.source.1.slice_zero (by omega)]

theorem Model.high (g : Model Q h b u v a) (i : ℕ) (hi : 8 < i) : slice Q i = 0 :=
  g.right.bound.slice_zero (by omega)

end J2.TwoTwentyFour.Seventh
