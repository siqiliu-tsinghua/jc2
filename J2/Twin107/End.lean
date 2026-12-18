module

public import J2.Twin107.Select
public import J2.Minors.Reflect
public import J2.Path.Apply

/-! # The sixth determinant has order 36 and degree at most 35 -/

@[expose] public section
noncomputable section
namespace J2.Twin107
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R H : Plane K} {z b v J u : K}
    {f g A B F W : K[X]} {i j m k l : ℕ} {p : Fin 2 → K}
variable [CharZero K] [IsAlgClosed K] {M : ℕ → K[X]}
open Minors Hankel

theorem Model.nonzero (h : Model P Q R f J p) (t : Minors.Table P Q P 70 100 5 M) :
    (principal M 6).det.coeff 36 ≠ 0 := by
  obtain ⟨A,ha,c,hc⟩ := t.change_scale (finProdFinEquiv : Slot ≃ Fin 6)
    (weight p) (degree p)
  let π := (expand K 2).toRingHom
  obtain ⟨D,hu,hd⟩ := h.blocks
  have hw (r s : Slot) :
      At (step r+step s) (π.mapMatrix A r s) (Matrix.blockDiagonal D r s) := by
    rw [← hd r s (ha r s)]
    exact h.initial (ha r s)
  have hh := At.det (r := step) (s := step) hw
  have hs : (∑ r, step r)+(∑ r, step r) = 36*2 := by
    simp [Fintype.sum_prod_type,Fin.sum_univ_succ,step]
  rw [hs,← RingHom.map_det] at hh
  change At (36*2) (expand K 2 A.det) _ at hh
  have hn := hh.coeff.trans_ne hu
  rw [coeff_expand_mul (by decide : 0 < 2),hc] at hn
  exact right_ne_zero_of_mul hn

theorem Model.impossible (h : Model P Q R f J p) : False := by
  have ht : Residue.Table P Q R 70 105 7 := h.table
  choose T hT using MomentOrder.moment_table ht (by decide) (by decide)
  have hn := h.nonzero (forward_table hT)
  have hs : Source (invert 7 70 P) (invert 7 105 Q) 480 720 4 :=
    ht.source h.source (by decide) (by decide) (by decide)
  exact hn (Minors.ceiling ht hT (by decide) (k := 252) (by decide)
    (MomentOrder.ratio_of_source hs) (by decide)
    (I := (Fin.val : Fin 6 → ℕ)) (J := Fin.val) (d := 5)
    (fun r => by omega) (fun s => by omega)
    (i := 36) (j := 1686) (by simp [Fin.sum_univ_succ]) (by decide))

theorem exclude (g : Routed P Q H z 2 3 85 35 85 35 5 2 5 3 9 ⟨85,5,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,_,h⟩ := input g.toBranch
  exact h.impossible

end J2.Twin107
