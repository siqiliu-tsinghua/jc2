module

public import J2.Small360.Compare

/-! # Matching the top coefficients of adjacent rows -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial
open scoped Classical

variable {K : Type*} [Field K] {P Q W U V : Plane K}
    {f g j p q l : K[X]} {a b c d E F A B D G L H T : ℤ} {u v z : K}
    {n r k m i : ℕ}

theorem entry_at (h : Layer a b F Q H q) (hb : 0 < b)
    (hw : wt (inward a b) (idx m n) = H-b*F) :
    q.coeff n = Q.coeff (idx m n) := by
  have hc := profile_coeff (homogeneous_face _ _ Q) (by decide : (1:Fin 2) ≠ 0)
    (by rw [inward_zero]; omega) hw
  change (col _).coeff _ = _ at hc
  rw [idx_right,h.row,coeff_face,ite_eq_left hw] at hc
  exact hc

theorem contact (t : Layer 0 1 F Q B g) (k : Layer a b F Q H q)
    (hb : 0 < b) (hw : b*B = H+a*n) :
    g.coeff n = q.coeff n := by
  have hh := t.top.le (bound_horizontal Q)
  have hm : ((F-B).toNat:ℤ) = F-B := Int.toNat_of_nonneg (by omega)
  rw [entry_at (m := (F-B).toNat) t (by decide) (by rw [wt_inward,idx_left,idx_right,hm]; ring)]
  exact (entry_at k hb (by rw [wt_inward,idx_left,idx_right,hm]; linear_combination hw)).symm

namespace Ray
variable (h : Ray P E c f)
include h

theorem height' (hw : E*H = h.A*B)
    (dg : h.A*q.natDegree = H*h.p.natDegree) :
    h.b*B = H+h.a*q.natDegree := by
  apply mul_left_cancel₀ h.pos.ne'
  linear_combination -h.b*hw - H*h.height - h.a*dg

variable [CharZero K]

theorem central (s : Stage P E c f Q F B D)
    (hs : 5*(E+B-D) = 2*E) (he : E*h.d = h.A*(E+B-D)) :
    ∃ u : K, u ≠ 0 ∧ f^3*s.g^5 = C u*s.j^5 := by
  have hv : 0 < E := h.ep
  have hd : c < E+B-D := by
    exact lt_of_mul_lt_mul_left (h.high.trans_eq he) h.pos.le
  have hr := s.first.rel s.other s.jac (by omega)
  have h₀ : RowRel E E f f := by unfold RowRel; rfl
  have hk := (h₀.pow 3).mul (hr.pow 5)
  rw [show (3:ℕ)*E+(5:ℕ)*B = (5:ℕ)*D by omega] at hk
  have hf := s.first.ne (by decide)
  exact hk.unique (s.rel.pow 5) hv.ne' hf
    (mul_ne_zero (pow_ne_zero _ hf) (pow_ne_zero _ (s.other.ne (by decide))))
    (pow_ne_zero _ (s.jac.ne (by decide)))

end Ray

end J2.Small360
