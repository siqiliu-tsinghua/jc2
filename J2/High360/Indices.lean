module

public import J2.High360.Return
public import J2.Residue.Two

/-! # The forward and reverse residue expansions in common coordinates -/

@[expose] public section
noncomputable section
namespace J2.High360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}

theorem indices (h : Branch P Q H z 120 2 3 72 24 4 1 24 3 18)
    (t : Horizontal P Q T 2 3 96 24)
    (hs : ∀ w : K, w ≠ 0 → (row T).rootMultiplicity w ≤ 24) :
    ∃ U V J, Face 2 3 24 3 24 U V (GD.unitLeading (col H)) J ∧
      AtIndex U V 48 300 25 0 ∧ AtIndex U V 48 300 26 0 ∧ AtIndex V (U^3) 72 800 73 0 := by
  obtain ⟨a,b,J,ha,hb,hf⟩ := Cover.face_coordinates h
  let U := MvPolynomial.C a*reindex (mixed (↑(4:ℕ)) (↑(1:ℕ))) (↑(2*24:ℕ)) 1 P
  let V := MvPolynomial.C b*reindex (mixed (↑(4:ℕ)) (↑(1:ℕ))) (↑(3*24:ℕ)) 1 Q
  have hp := t.minimal.horizontal t.left
  have hq := t.minimal.horizontal_right t.right
  have hu : (slice U (2*24)).eval 0 = 1 := by
    unfold U
    rw [slice_border,hf.first,← show ((GD.unitLeading (col H))^2).natDegree = 2*24 by
      rw [natDegree_pow,hf.degree],coeff_natDegree]
    exact (hf.monic.pow _).leadingCoeff
  have hv : (slice V (3*24)).eval 0 = 1 := by
    unfold V
    rw [slice_border,hf.second,← show ((GD.unitLeading (col H))^3).natDegree = 3*24 by
      rw [natDegree_pow,hf.degree],coeff_natDegree]
    exact (hf.monic.pow _).leadingCoeff
  have hfirst (i : ℕ) (hi : i < 300) (he : 28 < 1*4+i) : AtIndex U V 48 300 i 0 := by
    obtain ⟨n,R,hr⟩ := fraction hp.bound (by decide) hq.bound
    have hm := pow_ne_zero n t.top_orders.1
    obtain ⟨B,W,hw,_,hx⟩ := hr.cover hp (by decide) h.edge.pos h.leading_left.bound
      h.leading_right.bound ha hb (e := 28) rfl (N := 300) (by decide) (hu.trans_ne one_ne_zero)
    obtain ⟨l,hl⟩ := only_denominator t hs hr hm
    refine ⟨B,W,hw,?_⟩
    rw [← slice_coeff]
    exact hx.vanish (mul_ne_zero hm t.top_orders.1) hl h.edge.pos hi
      (fun hn => t.infinity hr hm hn (by decide) (by decide)) he
  refine ⟨U,V,J,hf,hfirst 25 (by decide) (by decide),hfirst 26 (by decide) (by decide),?_⟩
  have ht : Bound (mixed (↑(4:ℕ)) (↑(1:ℕ))) (P^3) (↑(3*(2*24):ℕ)) := by
    rw [Nat.cast_mul]; exact h.leading_left.bound.pow 3
  obtain ⟨n,R,hr⟩ := fraction hq.bound (by decide) (hp.bound.pow 3)
  have hm := pow_ne_zero n (second_orders t).1
  obtain ⟨B,W,hw,_,hx⟩ := hr.cover hq (by decide) h.edge.pos h.leading_right.bound ht hb
    (pow_ne_zero 3 ha) (e := 76) rfl (N := 800) (by decide) (hv.trans_ne one_ne_zero)
  rw [Nat.cast_mul (α := ℤ) 3 (2*24:ℕ),h.leading_left.bound.reindex_pow,map_pow,← mul_pow] at hw
  obtain ⟨⟨l,hl⟩,hd⟩ := reverse_bounds t hs hr hm
  refine ⟨B,W,hw,?_⟩
  rw [← slice_coeff]
  exact hx.vanish (mul_ne_zero hm (second_orders t).1) hl h.edge.pos (by decide) hd (by decide)

end J2.High360
