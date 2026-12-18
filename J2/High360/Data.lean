module

public import J2.High360.Strict

/-! # The two principal budgets after translating a ninth-order position to zero -/

@[expose] public section
noncomputable section
namespace J2.High360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}

theorem data (g : Routed P Q H z 2 3 96 24 84 24 4 1 12 3 k ⟨84,4,[]⟩) (a : K) :
    ∃ U V J B M, Face 2 3 12 3 24 U V ((GD.unitLeading (col H)).comp (X+C a)) J ∧
      Minors.Table U V B 48 180 1 M ∧ Limit M := by
  obtain ⟨α,β,J,hα,hβ,hf⟩ := Cover.face_coordinates g.toBranch
  have hw : mixed 4 1 = dir (-1) 4 := by funext i; fin_cases i <;> simp
  let U := MvPolynomial.C α*P
  let V := MvPolynomial.C β*Q
  have h : Face 2 3 12 3 24 (top U) (next V) (GD.unitLeading (col H)) J := by
    unfold top next U V
    rw [reindex_C_mul,reindex_C_mul,← hw]
    exact hf
  have hp : Bound (dir (-1) 4) U 24 := by rw [← hw]; exact g.leading_left.bound.C_mul α
  have hq : Bound (dir (-1) 4) V 36 := by rw [← hw]; exact g.leading_right.bound.C_mul β
  obtain ⟨T,t⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨hn,hd,ho⟩ := t.top_orders
  have hy : Bound (axis 1) U 48 := (t.minimal.horizontal t.left).bound.C_mul α
  have hu : (slice (top U) 48).eval 0 = 1 := by
    rw [slice_border,h.first,← show ((GD.unitLeading (col H))^2).natDegree = 48 by
      rw [natDegree_pow,h.degree],coeff_natDegree]
    exact (h.monic.pow _).leadingCoeff
  have hk : Keller U V := by
    obtain ⟨v,hv,hj⟩ := g.minimal.keller
    exact ⟨α*(β*v),mul_ne_zero hα (mul_ne_zero hβ hv),
      by rw [show U = _ from rfl,show V = _ from rfl,jac_C_mul_left,jac_C_mul_right,hj,map_mul,map_mul]⟩
  have hw' : Bound (dir 1 1) U 240 := (total_bound g.degrees.left).C_mul α
  have hn' : slice U 48 ≠ 0 := by rw [show U = _ from rfl,slice_scale]; exact mul_ne_zero (C_ne_zero.mpr hα) hn
  have hy' : Bound (axis 1) (top U) (↑(48:ℕ)) := reindex_y _ hy
  have hv : slice (top U) 48 ≠ 0 := fun e => one_ne_zero (by rw [← hu,e,eval_zero])
  obtain ⟨_,_,_,ht⟩ := RationalMinors.rows (Q := next V) hy' (by decide) hv 1
  obtain ⟨B,L,hL,hb,_⟩ := ht.jet hy' (by decide) (by rw [hu]; exact one_ne_zero)
    (by decide : 0 < 180)
  rw [hu,map_one,one_mul] at hb
  have hL' := hL.centered (by decide) a
  refine ⟨_,_,J,_,_,h.translate a,hL',Limit.move ?_ hL hL'⟩
  apply strict hk hy hp hq hw' hu hn' _ _ _ hL hb.symm
  · unfold U
    rw [slice_scale,natDegree_C_mul hα]
    exact hd
  · unfold U
    rw [slice_scale,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hα) hn),
      rootMultiplicity_C,zero_add]
    exact (ho 0).trans (by rw [t.order_zero g.centered]; rfl)
  obtain ⟨v,hv⟩ := four g.toBranch t g.centered
  refine ⟨v,?_⟩
  unfold U
  rw [slice_scale,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hα) hn),
    rootMultiplicity_C,zero_add,hv]

end J2.High360
