module

public import J2.Poles.Translate
public import J2.Residue.Column
public import J2.Sieve.Heights

/-! # A column whose highest coefficient may be nonconstant -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Poles

open Residue

variable {K : Type*} [Field K] {P Q H : Plane K} {r s g₀ M u D c₀ B k A n : ℕ} {z : K}

structure Principal (r s D c B k n : ℕ) (P Q : Plane K) (f W : Polynomial K) (J : K) : Prop where
  monic : f.Monic
  deg : f.natDegree = B
  root : f.rootMultiplicity 0 = k
  clock : ∃ S, Clock c D f S 1
  first : border P = f^r
  second : border Q = f^s
  jn : J ≠ 0
  equation : localJac (↑(r*D:ℕ)) (↑(s*D:ℕ)) P Q = C J*x K^((r+s)*D-c)
  bound : c ≤ (r+s)*D
  pos : 0 < r*B
  poly : Poly P Q (r*B) W
  top : (slice P (r*B)).natDegree = n
  secondHeight : Bound (axis 1) Q (↑(s*B:ℕ))

theorem principal_with_scalars [CharZero K] [IsAlgClosed K] (h : Branch P Q H z g₀ r s M B u 1 D c₀ k)
    (w : Normal P Q r s A B) (heq : A+B = g₀)
    (hi : r*D+r*A = u*(r*B)+n) (hl : n < r*B ∨ ∀ t : K, t ≠ 0 → (slice P (r*B)).rootMultiplicity t < r*B) :
    ∃ U V : Plane K, ∃ f W : Polynomial K, ∃ J : K, Principal r s D c₀ B k n U V f W J ∧
      CornerBound (dir 1 (↑(u+1:ℕ))) U n (r*B) ∧
      (∀ t : K, f.rootMultiplicity t = (col H).rootMultiplicity (t+z^u)) ∧
      (∀ t : K, t ≠ 0 → (slice U (r*B)).rootMultiplicity t = (slice P (r*B)).rootMultiplicity t) ∧
      ∃ b c : K, b ≠ 0 ∧ c ≠ 0 ∧ U = C b*centerFace (mixed u 1) (↑(r*D:ℕ)) 1 (z^u) P ∧
        V = C c*centerFace (mixed u 1) (↑(s*D:ℕ)) 1 (z^u) Q := by
  let U := centerFace (mixed u 1) (↑(r*D:ℕ)) 1 (z^u) P
  let V := centerFace (mixed u 1) (↑(s*D:ℕ)) 1 (z^u) Q
  let f := movedCol H (z^u)
  obtain ⟨p,q,hp,hq,hf,hg⟩ := h.powers
  obtain ⟨J,hJ,hj⟩ := h.col_chart.equation
  obtain ⟨hn,hd,ht,hz⟩ := h.moved
  have hu := h.leading_left.bound
  have hv := h.leading_right.bound
  rw [Nat.cast_one] at hu hv hf hg
  have hU : CornerBound (dir 1 (↑(u+1:ℕ))) U n (r*B) := by
    have he := centerFace_column hu (by omega) (z^u)
    rw [h.degrees.left] at he
    unfold CornerBound
    rw [wt_idx,dir_zero,dir_one]
    apply he.mono
    push_cast
    have h₀ := congrArg (Nat.cast : ℕ → ℤ) hi
    push_cast at h₀
    rw [← heq]
    push_cast
    linear_combination h₀
  let a := f.leadingCoeff⁻¹
  let b := a^r/p
  let c := a^s/q
  let g := f*Polynomial.C a
  have ha : a ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hn)
  have hm : g.Monic := Polynomial.monic_mul_leadingCoeff_inv hn
  have h₁ : g.natDegree = B := by
    dsimp only [g]; rw [Polynomial.natDegree_mul_C ha]; exact hd
  have h₂ : g.rootMultiplicity 0 = k := by
    dsimp only [g]
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hn (Polynomial.C_ne_zero.mpr ha)),
      Polynomial.rootMultiplicity_C,add_zero]
    exact ht
  have h₃ : border (C b*U) = g^r := by
    rw [map_mul,border_C,show border U = Polynomial.C p*f^r from centerFace_border hu hf _,
      ← mul_assoc,← map_mul,show b*p = a^r from div_mul_cancel₀ _ hp,map_pow,mul_comm]
    exact (mul_pow f _ _).symm
  have h₄ : border (C c*V) = g^s := by
    rw [map_mul,border_C,show border V = Polynomial.C q*f^s from centerFace_border hv hg _,
      ← mul_assoc,← map_mul,show c*q = a^s from div_mul_cancel₀ _ hq,map_pow,mul_comm]
    exact (mul_pow f _ _).symm
  have hb : b ≠ 0 := div_ne_zero (pow_ne_zero _ ha) hp
  have hc : c ≠ 0 := div_ne_zero (pow_ne_zero _ ha) hq
  have hx := (h.minimal.horizontal w.left).bound
  have hy := (h.minimal.horizontal_right w.right).bound
  have hU' := hU.C_mul b
  have hh : (slice (C b*U) (r*B)).eval 0 = 1 := by
    have hd' : (g^r).natDegree = r*B := by rw [Polynomial.natDegree_pow,h₁]
    rw [slice_border,h₃,← hd',Polynomial.coeff_natDegree,(hm.pow r).leadingCoeff]
  have hh' : (slice (C b*U) (r*B)).natDegree = n := by
    refine le_antisymm (hU'.slice_degree (by rw [wt_idx,dir_zero,dir_one]; omega)) (Polynomial.le_natDegree_of_ne_zero ?_)
    exact Bound.center_vertex (u := u) (E := r*D) hu hx
      (mem_face_iff.mp w.left.mem).1 hb (z^u) hi
  have ht' (t : K) (ht : t ≠ 0) : (slice (C b*U) (r*B)).rootMultiplicity t < r*B := by
    rcases hl with hl|hl
    · exact (order_le_degree _ _).trans_lt (hh'.trans_lt hl)
    · rw [show _ = _ from hu.center_order hx hb (z^u) hh ht]
      exact hl _ ht
  obtain ⟨W,hW⟩ := h.minimal.keller.column_poly_of_orders (u := u) (E := r*D) (F := s*D) (b := c) (m := r*B)
    hu hv hx (Nat.mul_pos h.degrees.left_pos (by have := h.edge.height; omega)) hh ht'
  have ht'': ∃ S, Clock c₀ D g S 1 := by
    obtain ⟨S,hS⟩ := h.col_clock
    exact Clock_scaled ⟨_,hS.translate_one _⟩ ha
  refine ⟨C b*U,C c*V,g,W,b*c*J,⟨hm,h₁,h₂,ht'',h₃,h₄,mul_ne_zero (mul_ne_zero hb hc) hJ,
    ?_,h.col_chart.bound,Nat.mul_pos h.degrees.left_pos (by have := h.edge.height; omega),hW,hh',
    hy.center_y _ _ _ _⟩,hU',?_,fun _ ht => hu.center_order hx hb (z^u) hh ht,b,c,hb,hc,rfl,rfl⟩
  · rw [localJac_scale]
    unfold U V
    rw [hj,← mul_assoc,← map_mul]
  intro t
  rw [show g = f*Polynomial.C a from rfl,scaled_order hn ha]
  unfold movedCol
  rw [order_comp h.col_ne (by rw [map_add,Polynomial.derivative_C];simp),Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]

theorem principal_with_orders [CharZero K] [IsAlgClosed K] (h : Branch P Q H z g₀ r s M B u 1 D c₀ k)
    (w : Normal P Q r s A B) (heq : A+B = g₀)
    (hi : r*D+r*A = u*(r*B)+n) (hl : n < r*B ∨ ∀ t : K, t ≠ 0 → (slice P (r*B)).rootMultiplicity t < r*B) :
    ∃ U V : Plane K, ∃ f W : Polynomial K, ∃ J : K, Principal r s D c₀ B k n U V f W J ∧
      CornerBound (dir 1 (↑(u+1:ℕ))) U n (r*B) ∧
      (∀ t : K, f.rootMultiplicity t = (col H).rootMultiplicity (t+z^u)) ∧
      ∀ t : K, t ≠ 0 → (slice U (r*B)).rootMultiplicity t = (slice P (r*B)).rootMultiplicity t := by
  obtain ⟨U,V,f,W,J,g,hp,ho,hr,_⟩ := principal_with_scalars h w heq hi hl
  exact ⟨U,V,f,W,J,g,hp,ho,hr⟩

theorem principal_of_orders [CharZero K] [IsAlgClosed K] (h : Branch P Q H z g₀ r s M B u 1 D c₀ k)
    (w : Normal P Q r s A B) (heq : A+B = g₀)
    (hi : r*D+r*A = u*(r*B)+n) (hl : n < r*B ∨ ∀ t : K, t ≠ 0 → (slice P (r*B)).rootMultiplicity t < r*B) :
    ∃ U V : Plane K, ∃ f W : Polynomial K, ∃ J : K, Principal r s D c₀ B k n U V f W J ∧
      CornerBound (dir 1 (↑(u+1:ℕ))) U n (r*B) ∧
      ∀ t : K, f.rootMultiplicity t = (col H).rootMultiplicity (t+z^u) := by
  obtain ⟨U,V,f,W,J,g,hp,ho,_⟩ := principal_with_orders h w heq hi hl
  exact ⟨U,V,f,W,J,g,hp,ho⟩

end J2.Poles
