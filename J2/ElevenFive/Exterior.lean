module

public import J2.ElevenFive.Column
public import J2.Poles.Lower
public import J2.Local.Right
public import J2.Poles.TripleRange
public import J2.Poles.TripleFourFace

/-! # The fourth-order pole bounds the horizontal degrees of both outputs -/

@[expose] public section
noncomputable section
namespace J2.ElevenFive
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q R S H B : Plane K} {f : Polynomial K}
    {J z a b β c d : K} {γ m n i j : ℕ}

namespace Data
variable [CharZero K] [IsAlgClosed K] (h : Data P Q R f J)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem equation' : localJac 20 12 Q P = MvPolynomial.C (-J)*x K^29 := by
  rw [map_neg,neg_mul,← show localJac 12 20 P Q = MvPolynomial.C J*x K^29 from h.equation]
  unfold localJac
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem tall : Tall Q 20 3 (f^5) := by
  have hn := pow_ne_zero 5 h.monic.ne_zero
  refine ⟨by decide,by decide,layer_border h.second hn _,?_,by rw [natDegree_pow,h.degree]; decide⟩
  apply not_full_of_order hn (z := 0)
  · rw [order_pow h.monic.ne_zero,h.root]; decide
  · rw [order_pow h.monic.ne_zero,h.root,natDegree_pow,h.degree]; decide

theorem outer : Guides Q 20 P 12 12 ∧ Sector Q 60 20 := by
  obtain ⟨hg,hv⟩ := h.tall.outer (layer_border h.first (pow_ne_zero _ h.monic.ne_zero) 12)
    (neg_ne_zero.mpr h.jn) (by decide : (↑(29:ℕ):ℤ) = 20+12-3) h.equation'
  refine ⟨hg,by decide,rfl,?_,?_⟩
  · rw [MvPolynomial.mem_support_iff,← border_coeff,h.second]
    have hd : (f^5).natDegree = 60 := by rw [natDegree_pow,h.degree]
    rw [← hd,coeff_natDegree,(h.monic.pow 5).leadingCoeff]
    exact one_ne_zero
  intro w a hy hx ha hp t
  have hh := (hv hy hx ha hp t).2
  omega

theorem diagonal : Diagonal Q 60 20 1 := by
  obtain ⟨T,hs⟩ := h.swap_table (by decide) (by decide) 2
  have hj := (h.table.source h.source (E' := 24) (F' := 40) (by decide) rfl rfl).swap.power 2
  have hq : invert 1 (3*12*2) (P^2) = (invert 1 (3*12) P)^2 := by
    unfold invert
    rw [Nat.cast_mul (3*12) 2,mul_comm (↑(3*12:ℕ):ℤ),mul_assoc,h.table.first.reindex_pow]
  rw [← hq] at hj
  exact h.outer.2.diagonal hs (by decide) hj (by decide) (h.pole hs)
    (d := 9) rfl rfl rfl

theorem lower : ∃ U V W, Data U V W f J ∧ Bound (axis 0) V 20 ∧ Bound (axis 0) U 12 := by
  let A := fun V => ∃ U W, Data U V W f J
  have hs : ∀ ⦃V l⦄ (z : K), A V → 0 < l → l ≤ 1 → A (subst (x K) (shiftY l z) V) := by
    rintro V l z ⟨U,W,g⟩ hl hu
    exact ⟨_,_,g.shear hl hu z,g.root⟩
  obtain ⟨V,⟨U,W,g⟩,hv⟩ := Diagonal.lower (m := 60) (E := 20) A
    (by rintro V ⟨U,W,g⟩; exact g.diagonal) hs ⟨P,R,h⟩ le_rfl le_rfl h.table.second
  exact ⟨U,V,W,g,hv,g.outer.1.right (by decide) (by decide) g.outer.2.vertex
    (by decide) hv (g.table.second.axis_of_level (by decide))⟩

end Data

end J2.ElevenFive
