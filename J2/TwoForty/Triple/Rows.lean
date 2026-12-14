module

public import J2.TwoForty.Triple.Angle

/-! # Sparse polynomials in the three odd rows -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open Polynomial

variable {K : Type*} [Field K] {E F P : Plane K} {u J : K} {i n : ℕ} {t d : ℤ}

/-- The allowed exponents after imposing both the degree and the fourfold grid. -/
theorem slot (hg : Four P t) (hb : Bound (slope 5) P d)
    {j : ℕ} (hx : (coeffX P i).coeff j ≠ 0) :
    4 ∣ (i:ℤ)-j-t ∧ 5*(j:ℤ) ≤ d+i := by
  refine ⟨Classical.byContradiction fun hn => hx (four_entry hg hn),?_⟩
  rw [coeffX_coeff] at hx
  have hh := hb _ (MvPolynomial.mem_support_iff.mpr hx)
  rw [wt_dir,idx_left,idx_right] at hh
  omega

theorem Physical.deg_e (h : Physical E F u J) (hi : i ≤ 4) : (coeffX E i).natDegree ≤ 9 :=
  h.left.coeffX_le (by decide) (by omega)

theorem Physical.deg_f (h : Physical E F u J) (hi : i ≤ 4) : (coeffX F i).natDegree ≤ 12 :=
  h.right.coeffX_le (by decide) (by omega)

def e1 (a2 a6 : K) :=
  term 2 a2+term 6 a6

theorem Physical.e1_shape (h : Physical E F u J) :
    ∃ a2 a6, coeffX E 1 = e1 a2 a6 := by
  refine ⟨((coeffX E 1).coeff 2),((coeffX E 1).coeff 6),?_⟩
  ext j
  simp only [e1,coeff_add,term_coeff]
  by_cases h2 : j = 2
  · simp [h2]
  by_cases h6 : j = 6
  · simp [h6]
  simp only [ite_eq_right h2,ite_eq_right h6,add_zero]
  by_contra hn
  have hh := slot h.ge h.left hn
  omega

def f1 (b1 b5 b9 : K) :=
  term 1 b1+term 5 b5+term 9 b9

theorem Physical.f1_shape (h : Physical E F u J) :
    ∃ b1 b5 b9, coeffX F 1 = f1 b1 b5 b9 := by
  refine ⟨((coeffX F 1).coeff 1),((coeffX F 1).coeff 5),((coeffX F 1).coeff 9),?_⟩
  ext j
  simp only [f1,coeff_add,term_coeff]
  by_cases h1 : j = 1
  · simp [h1]
  by_cases h5 : j = 5
  · simp [h5]
  by_cases h9 : j = 9
  · simp [h9]
  simp only [ite_eq_right h1,ite_eq_right h5,ite_eq_right h9,add_zero]
  by_contra hn
  have hh := slot h.gf h.right hn
  omega

def e3 (a0 a4 a8 : K) :=
  term 0 a0+term 4 a4+term 8 a8

theorem Physical.e3_shape (h : Physical E F u J) :
    ∃ a0 a4 a8, coeffX E 3 = e3 a0 a4 a8 := by
  refine ⟨((coeffX E 3).coeff 0),((coeffX E 3).coeff 4),((coeffX E 3).coeff 8),?_⟩
  ext j
  simp only [e3,coeff_add,term_coeff]
  by_cases h0 : j = 0
  · simp [h0]
  by_cases h4 : j = 4
  · simp [h4]
  by_cases h8 : j = 8
  · simp [h8]
  simp only [ite_eq_right h0,ite_eq_right h4,ite_eq_right h8,add_zero]
  by_contra hn
  have hh := slot h.ge h.left hn
  omega

def f3 (b3 b7 b11 : K) :=
  term 3 b3+term 7 b7+term 11 b11

theorem Physical.f3_shape (h : Physical E F u J) :
    ∃ b3 b7 b11, coeffX F 3 = f3 b3 b7 b11 := by
  refine ⟨((coeffX F 3).coeff 3),((coeffX F 3).coeff 7),((coeffX F 3).coeff 11),?_⟩
  ext j
  simp only [f3,coeff_add,term_coeff]
  by_cases h3 : j = 3
  · simp [h3]
  by_cases h7 : j = 7
  · simp [h7]
  by_cases h11 : j = 11
  · simp [h11]
  simp only [ite_eq_right h3,ite_eq_right h7,ite_eq_right h11,add_zero]
  by_contra hn
  have hh := slot h.gf h.right hn
  omega

def e5 (a2 a6 a10 : K) :=
  term 2 a2+term 6 a6+term 10 a10

theorem Physical.e5_shape (h : Physical E F u J) :
    ∃ a2 a6 a10, coeffX E 5 = e5 a2 a6 a10 := by
  refine ⟨((coeffX E 5).coeff 2),((coeffX E 5).coeff 6),((coeffX E 5).coeff 10),?_⟩
  ext j
  simp only [e5,coeff_add,term_coeff]
  by_cases h2 : j = 2
  · simp [h2]
  by_cases h6 : j = 6
  · simp [h6]
  by_cases h10 : j = 10
  · simp [h10]
  simp only [ite_eq_right h2,ite_eq_right h6,ite_eq_right h10,add_zero]
  by_contra hn
  have hh := slot h.ge h.left hn
  omega

def f5 (b1 b5 b9 b13 : K) :=
  term 1 b1+term 5 b5+term 9 b9+term 13 b13

theorem Physical.f5_shape (h : Physical E F u J) :
    ∃ b1 b5 b9 b13, coeffX F 5 = f5 b1 b5 b9 b13 := by
  refine ⟨((coeffX F 5).coeff 1),((coeffX F 5).coeff 5),((coeffX F 5).coeff 9),((coeffX F 5).coeff 13),?_⟩
  ext j
  simp only [f5,coeff_add,term_coeff]
  by_cases h1 : j = 1
  · simp [h1]
  by_cases h5 : j = 5
  · simp [h5]
  by_cases h9 : j = 9
  · simp [h9]
  by_cases h13 : j = 13
  · simp [h13]
  simp only [ite_eq_right h1,ite_eq_right h5,ite_eq_right h9,ite_eq_right h13,add_zero]
  by_contra hn
  have hh := slot h.gf h.right hn
  omega

def variation (n : ℕ) (A B p q : Polynomial K) :=
  C (3-(n:K))*(p*derivative B)-C 4*(derivative p*B)+
    C 3*(A*derivative q)-C (4-(n:K))*(derivative A*q)

theorem Physical.jac_row (h : Physical E F u J) (hi : 0 < i) :
    coeffX (localJac 3 4 E F) i = 0 := by
  rw [h.equation,show MvPolynomial.C J = x K^0*vertical (C J) by simp,
    coeffX_x_vertical,ite_eq_right hi.ne']

theorem Physical.var1 (h : Physical E F u J) :
    variation 1 (border E) (border F) (coeffX E 1) (coeffX F 1) = 0 := by
  have ht := h.jac_row (by decide : 0 < 1)
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_radial,coeffX_dy] at ht
  norm_num [variation,map_ofNat] at ht ⊢
  linear_combination ht

theorem Physical.var3 (h : Physical E F u J)
    (he : coeffX E 1 = 0) (hf : coeffX F 1 = 0) :
    variation 3 (border E) (border F) (coeffX E 3) (coeffX F 3) = 0 := by
  have ht := h.jac_row (by decide : 0 < 3)
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_radial,coeffX_dy] at ht
  norm_num [variation,map_ofNat,he,hf] at ht ⊢
  linear_combination ht

theorem Physical.var5 (h : Physical E F u J)
    (he : coeffX E 1 = 0) (hf : coeffX F 1 = 0)
    {w : K} (hp : coeffX E 3 = C w) (hq : coeffX F 3 = 0) :
    variation 5 (border E) (border F) (coeffX E 5) (coeffX F 5) = 0 := by
  have ht := h.jac_row (by decide : 0 < 5)
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_radial,coeffX_dy] at ht
  norm_num [variation,map_ofNat,he,hf,hp,hq] at ht ⊢
  linear_combination ht

end J2.TwoForty.First
