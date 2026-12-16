module

public import J2.OrbitNines.Select
public import J2.Minors.Reflect
public import J2.Path.Apply

/-! # The sixth Hankel determinant is nonzero at index 99 and has degree at most 98 -/

@[expose] public section
noncomputable section
namespace J2.OrbitNines
open Polynomial Residue Poles Minors Hankel

variable {K : Type*} [Field K] {P Q R H U V G D : Plane K}
    {u v a b z w t J : K} {f g A B T : K[X]}
    {m n i j l k r s d E : ℕ}
open scoped Classical
variable [CharZero K] [IsAlgClosed K] {p : Fin 3 → K} {M : ℕ → K[X]}

/-- After doubling the grading the three even columns have step 15
and the three odd columns have step 18. Only the diagonal contributes. -/
theorem Model.nonzero (h : Model P Q R f J p) (t : Minors.Table P Q P 70 100 5 M) :
    (principal M 6).det.coeff 99 ≠ 0 := by
  obtain ⟨A,ha,c,hc⟩ := t.change_scale (finProdFinEquiv : Slot ≃ Fin 6)
    (weight p) (degree p)
  let π := (expand K 2).toRingHom
  let u (r : Slot) := (expand K 2 (A r r)).coeff (step r+step r)
  have hu : (Matrix.diagonal u).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun r _ => (h.leading (ha r r)).mpr rfl
  have hw (r s : Slot) :
      At (step r+step s) (π.mapMatrix A r s) (Matrix.diagonal u r s) := by
    by_cases he : r = s
    · subst s
      rw [Matrix.diagonal_apply_eq]
      exact h.initial (ha r r)
    rw [Matrix.diagonal_apply_ne _ he,← not_ne_iff.mp (mt (h.leading (ha r s)).mp he)]
    exact h.initial (ha r s)
  have hh := At.det (r := step) (s := step) hw
  have hs : (∑ r, step r)+(∑ r, step r) = 99*2 := by
    simp [Fintype.sum_prod_type,Fin.sum_univ_succ,step]
  rw [hs,← RingHom.map_det] at hh
  change At (99*2) (expand K 2 A.det) _ at hh
  have hn := hh.coeff.trans_ne hu
  rw [coeff_expand_mul (by decide : 0 < 2),hc] at hn
  exact right_ne_zero_of_mul hn

theorem Model.impossible (h : Model P Q R f J p) : False := by
  have ht : Residue.Table P Q R 70 105 10 := h.table
  choose T hT using MomentOrder.moment_table ht (by decide) (by decide)
  have hn := h.nonzero (forward_table hT)
  have hs : Source (invert 10 70 P) (invert 10 105 Q) 672 1008 6 :=
    ht.source h.source (by decide) (by decide) (by decide)
  exact hn (Minors.ceiling ht hT (by decide) (k := 360) (by decide)
    (MomentOrder.ratio_of_source hs) (by decide)
    (I := (Fin.val : Fin 6 → ℕ)) (J := Fin.val) (d := 5)
    (fun r => by omega) (fun s => by omega)
    (i := 99) (j := 2361) (by simp [Fin.sum_univ_succ]) (by decide))

theorem exclude (g : Routed P Q H z 2 3 77 35 77 35 7 3 14 4 9 ⟨77,7,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,_,h⟩ := input g.toBranch
  exact h.impossible

end J2.OrbitNines
