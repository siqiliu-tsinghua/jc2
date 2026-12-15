module

public import J2.TwoRoots.Column
public import J2.Residue.Equality

/-! # Simultaneous monic normalization retaining the map from the original variables -/

@[expose] public section
noncomputable section
namespace J2.Eighteen
open Residue

variable {K : Type*} [Field K] {P Q H R U V B W : Plane K} {v w J z a b : K}
    {i j k m n l d c N : ℕ}
structure Frame (P Q : Plane K) : Prop where
  chart : Chart P Q 2 3 24 3 18
  mp : MonicY P 48
  mq : MonicY Q 72
  lp : Level (dir 1 5) P 48
  lq : Level (dir 1 5) Q 72

open MvPolynomial

theorem monic (h : Level (dir 1 5) P m) (hn : border P ≠ 0)
    (hd : (border P).natDegree = m) :
    ∃ a : K, a ≠ 0 ∧ MonicY (C a*P) m := by
  have hl := Polynomial.leadingCoeff_ne_zero.mpr hn
  refine ⟨_,inv_ne_zero hl,(h.C_mul _).axis_of_level (by decide),?_⟩
  have ht : Bound (dir 1 ↑(5:ℕ)) (C (border P).leadingCoeff⁻¹*P) ((m:ℤ)*↑(5:ℕ)) := h.C_mul _
  rw [ht.slice_corner,map_mul,border_C,Polynomial.coeff_C_mul,← hd,Polynomial.coeff_natDegree,
    inv_mul_cancel₀ hl,map_one]

theorem starts (h : Starts P n) (ha : a ≠ 0) : Starts (C a*P) n := by
  have hu := Polynomial.C_ne_zero.mpr ha
  refine ⟨by rw [map_mul,border_C]; exact mul_ne_zero hu h.ne,?_⟩
  rw [map_mul,border_C,Polynomial.natTrailingDegree_mul hu h.ne,
    Polynomial.natTrailingDegree_C,zero_add,h.ord]

theorem input [CharZero K] (h : Branch P Q H z 96 2 3 72 24 4 1 24 3 18) :
    ∃ A B U V : Plane K, Bound (mixed 4 1) A 48 ∧ Bound (mixed 4 1) B 72 ∧
      Moved (reindex (mixed 4 1) 48 1 A) (reindex (mixed 4 1) 72 1 B) U V ∧ Frame U V := by
  obtain ⟨U,V,⟨p,hp,hU,hV⟩,g,hu,hv,hd⟩ := h.column_input (γ := 5) rfl rfl
  have he : (border V).natDegree = 72 := by
    obtain ⟨_,q,_,hq,_,hg⟩ := h.powers
    have hb := h.leading_right.bound
    rw [Nat.cast_one] at hb hg
    rw [hV,border_subst,hb.border_reindex,hg,map_add,border_y,border_along,Polynomial.natDegree_comp,
      Polynomial.natDegree_X_add_C,mul_one]
    change (col _).natDegree = _
    rw [map_mul,map_pow,col_C,Polynomial.natDegree_C_mul hq,Polynomial.natDegree_pow,h.col_degree]
  obtain ⟨a,ha,ma⟩ := monic hu g.first.ne hd
  obtain ⟨b,hb,mb⟩ := monic hv g.second.ne he
  obtain ⟨J,hn,hJ⟩ := g.equation
  refine ⟨C a*P,C b*Q,C a*U,C b*V,h.leading_left.bound.C_mul _,h.leading_right.bound.C_mul _,
    ⟨p,hp,?_,?_⟩,⟨g.left,g.right,g.coprime,g.dp,g.heavy,g.bound,starts g.first ha,
      starts g.second hb,_,mul_ne_zero (mul_ne_zero ha hb) hn,?_⟩,ma,mb,hu.C_mul _,hv.C_mul _⟩
  · rw [hU,reindex_C_mul,map_mul,subst_C]
    rfl
  · rw [hV,reindex_C_mul,map_mul,subst_C]
    rfl
  rw [localJac_scale,hJ,← mul_assoc,← map_mul]

namespace Frame
variable (h : Frame P Q)
include h

theorem source : Source P Q 48 72 3 := by
  obtain ⟨J,_,he⟩ := h.chart.equation
  exact ⟨J,he⟩

theorem tables : (∃ R, Table P Q R 48 72 5) ∧ (∃ S, Table Q P S 72 48 5) :=
  ⟨table h.mp (by decide) (by decide) h.lp h.lq,table h.mq (by decide) (by decide) h.lq h.lp⟩

theorem shift (a : K) (hi : 0 < i) (hi' : i ≤ 5) :
    Frame (subst (x K) (shiftY i a) P) (subst (x K) (shiftY i a) Q) := by
  obtain ⟨⟨R,t⟩,⟨S,u⟩⟩ := h.tables
  have ht := t.shear hi' a
  exact ⟨h.chart.shift (by simp [shiftY,hi.ne']) (by simp [shiftY,x,y]),ht.monic,
    (u.shear hi' a).monic,ht.first,ht.second⟩

theorem along (p : Shifts 2 3 3 18 P Q U V) : Frame U V := by
  induction p with
  | refl => exact h
  | push _ t hi _ _ ih => exact ih.shift _ t.ap (by omega)

end Frame

end J2.Eighteen
