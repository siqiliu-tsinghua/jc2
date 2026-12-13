module

public import J2.Residue.Column
public import J2.NinetyNine.EightSupport
public import J2.NinetyNine.SixEnd

/-!
# Degree 108 with the (24,9) crossing

Here the upper vertex is (27,9). Its contribution is a degree-six
leading coefficient on the first polynomial in the column chart.
-/

@[expose] public section
noncomputable section
namespace J2.HundredEight

open Residue NinetyNine
variable {K : Type*} [Field K] {P Q H : Plane K} {k : ℕ}
  {z J : K} {f W : Polynomial K}

structure Pair (k : ℕ) (P Q : Plane K) (f W : Polynomial K) (J : K) : Prop where
  poly : Poly P Q 18 W
  top : (slice P 18).natDegree = 6
  secondHeight : Bound (axis 1) Q 27
  monic : f.Monic
  deg : f.natDegree = 9
  root : f.rootMultiplicity 0 = k
  first : border P = f^2
  second : border Q = f^3
  jn : J ≠ 0
  equation : localJac 6 9 P Q = MvPolynomial.C J*x K^13

theorem Pair.source (h : Pair k P Q f W J) : Source P Q 6 9 2 :=
  ⟨J,by norm_num; exact h.equation⟩

theorem normal {A b : ℕ} [CharZero K]
    (h : Branch P Q H z 36 2 3 24 9 3 1 3 2 k)
    (w : Normal P Q 2 3 A b) (hg : A+b = 36) : Normal P Q 2 3 27 9 := by
  have h₁ := h.height_le w
  have h₂ := h.slope_le w
  have h₃ : b = 9 := by omega
  have h₄ : A = 27 := by omega
  rwa [h₃,h₄] at w

open MvPolynomial in
theorem input [CharZero K] [IsAlgClosed K] (h : Branch P Q H z 36 2 3 24 9 3 1 3 2 k)
    (w : Normal P Q 2 3 27 9) :
    ∃ U V : Plane K, ∃ f W : Polynomial K, ∃ J : K, Pair k U V f W J ∧ Bound (dir 1 4) U 78 := by
  let U := centerFace (mixed 3 1) 6 1 (z^3) P
  let V := centerFace (mixed 3 1) 9 1 (z^3) Q
  let f := movedCol H (z^3)
  obtain ⟨p,q,hp,hq,hf,hg⟩ := h.powers
  obtain ⟨J,hJ,hj⟩ := h.col_chart.equation
  obtain ⟨hn,hd,ht,_⟩ := h.moved
  have hu := h.leading_left.bound
  have hv := h.leading_right.bound
  norm_num at hu hv hf hg hj
  have hU : Bound (dir 1 4) U 78 := by
    have he := centerFace_column hu (by decide) (z^3)
    rw [h.degrees.left] at he
    norm_num at he ⊢
    exact he
  let a := f.leadingCoeff⁻¹
  let b := a^2/p
  let c := a^3/q
  let g := f*Polynomial.C a
  have ha : a ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hn)
  have hm : g.Monic := Polynomial.monic_mul_leadingCoeff_inv hn
  have h₁ : g.natDegree = 9 := by
    dsimp only [g]; rw [Polynomial.natDegree_mul_C ha]; exact hd
  have h₂ : g.rootMultiplicity 0 = k := by
    dsimp only [g]
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hn (Polynomial.C_ne_zero.mpr ha)),
      Polynomial.rootMultiplicity_C,add_zero]
    exact ht
  have h₃ : border (C b*U) = g^2 := by
    rw [map_mul,border_C,show border U = Polynomial.C p*f^2 from centerFace_border hu hf _,
      ← mul_assoc,← map_mul,show b*p = a^2 from div_mul_cancel₀ _ hp,map_pow,mul_comm]
    exact (mul_pow f _ _).symm
  have h₄ : border (C c*V) = g^3 := by
    rw [map_mul,border_C,show border V = Polynomial.C q*f^3 from centerFace_border hv hg _,
      ← mul_assoc,← map_mul,show c*q = a^3 from div_mul_cancel₀ _ hq,map_pow,mul_comm]
    exact (mul_pow f _ _).symm
  have hb : b ≠ 0 := div_ne_zero (pow_ne_zero _ ha) hp
  have hc : c ≠ 0 := div_ne_zero (pow_ne_zero _ ha) hq
  have hx := (h.minimal.horizontal w.left).bound
  have hy := (h.minimal.horizontal_right w.right).bound
  have hU' := hU.C_mul b
  have hh : (slice (C b*U) 18).eval 0 = 1 := by
    have hd' : (g^2).natDegree = 18 := by rw [Polynomial.natDegree_pow,h₁]
    rw [slice_border,h₃,← hd',Polynomial.coeff_natDegree,(hm.pow 2).leadingCoeff]
  have hh' : (slice (C b*U) 18).natDegree = 6 := by
    refine le_antisymm (hU'.slice_degree (by decide)) (Polynomial.le_natDegree_of_ne_zero ?_)
    exact h.leading_left.bound.center_vertex (u := 3) (E := 6) hx
      (mem_face_iff.mp w.left.mem).1 hb (z^3) (by decide)
  obtain ⟨W,hW⟩ := h.minimal.keller.column_poly (u := 3) (E := 6) (F := 9) (b := c) (m := 18)
    h.leading_left.bound h.leading_right.bound hx (by decide) hh (hh'.trans_lt (by decide))
  refine ⟨C b*U,C c*V,g,W,b*c*J,⟨hW,hh',hy.center_y _ _ _ _,hm,h₁,h₂,h₃,h₄,
    mul_ne_zero (mul_ne_zero hb hc) hJ,?_⟩,hU'⟩
  rw [localJac_scale,show localJac 6 9 U V = C J*x K^13 from hj,← mul_assoc,← map_mul]

variable [CharZero K] [IsAlgClosed K]

theorem Pair.degree (h : Pair k P Q f W J) (hp : Bound (dir 1 4) P 78) :
    W.natDegree ≤ 3 := by
  by_cases hn : W = 0
  · simp [hn]
  obtain ⟨_,l,hl,hle,_,ht⟩ := h.poly.direction (by decide) hp (by decide) (by rw [h.top]; decide)
    hn h.source (by decide) (by decide) (by decide)
  norm_num at ht
  by_contra! hg
  have hh := mul_le_mul_of_nonneg_right (show 4+((3:ℤ)-W.natDegree) ≤ 3 by omega)
    (Int.natCast_nonneg l)
  omega

theorem Pair.cluster (h : Pair k P Q f W J) (hp : Bound (dir 1 4) P 78) :
    ∃ R, Cluster k P Q R f J ∧ entry R 3 17 = W.coeff 3 := by
  obtain ⟨B,R,hR,hB,he⟩ := h.poly.jet (by decide) (by decide : 0 < 30)
  exact ⟨R,⟨⟨B,hR,hB⟩,(he 4 (by decide)).trans (Polynomial.coeff_eq_zero_of_natDegree_lt
    ((h.degree hp).trans_lt (by decide))),h.monic,h.deg,h.root,h.first,h.second,h.jn,h.equation⟩,
    he 3 (by decide)⟩

theorem Pair.no_six (h : Pair 6 P Q f W J) (hp : Bound (dir 1 4) P 78) : False :=
  (h.cluster hp).choose_spec.1.no_six

theorem Pair.three (h : Pair 8 P Q f W J) (hp : Bound (dir 1 4) P 78) :
    W ≠ 0 ∧ W.natDegree = 3 := by
  obtain ⟨R,hr,he⟩ := h.cluster hp
  have hn : W.coeff 3 ≠ 0 := he.symm.trans_ne hr.entry_three
  exact ⟨fun hz => hn (by rw [hz,Polynomial.coeff_zero]),
    le_antisymm (h.degree hp) (Polynomial.le_natDegree_of_ne_zero hn)⟩

end J2.HundredEight
