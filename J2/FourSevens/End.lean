module

public import J2.FourSevens.Model
public import J2.Minors.Anti
public import J2.Path.Apply

/-! # The fourth determinant is nonzero at 36 and has degree at most 35 -/

@[expose] public section
noncomputable section
namespace J2.FourSevens
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V G R H : Plane K} {z w v J : K} {f g L : K[X]} {i j q : ℕ}

open scoped Classical

open Minors Hankel

theorem Model.impossible (h : Model P Q R f J) : False := by
  have ht : Residue.Table P Q R 80 120 3 := h.table
  choose T hT using MomentOrder.moment_table ht (by decide) (by decide)
  have t : Minors.Table P Q P 80 100 3 (forward T 80) := forward_table hT
  have hn := anti_leading (m := 3) (n := 9) (M := forward T 80)
    (fun j hj => (h.initial (t j hj) hj).1)
    (fun j hl hj => (h.initial (t j hj) hj).2.1 hl)
    ((h.initial (t 3 (by decide)) (by decide)).2.2 rfl)
  have hs : Source (invert 3 80 P) (invert 3 120 Q) 224 336 2 :=
    ht.source h.source (by decide) (by decide) (by decide)
  exact hn (Minors.ceiling ht hT (by decide) (k := 123) (by decide)
    (MomentOrder.ratio_of_source hs) (by decide)
    (I := (Fin.val : Fin 4 → ℕ)) (J := Fin.val) (d := 3)
    (fun r => by omega) (fun s => by omega)
    (i := 36) (j := 492) (by simp [Fin.sum_univ_succ]) (by decide))

theorem exclude (g : Routed P Q H z 2 3 72 40 72 40 2 1 8 1 28 ⟨72,8,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,h⟩ := input g.toBranch
  exact h.impossible

end J2.FourSevens
