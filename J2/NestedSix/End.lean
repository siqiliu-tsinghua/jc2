module

public import J2.NestedSix.Cells
public import J2.Minors.Reflect
public import J2.Path.Apply

/-! # Two independent linear terms force order 100 for a determinant of degree at most 96 -/

@[expose] public section
noncomputable section
namespace J2.NestedSix
open Polynomial Residue Poles
open scoped Classical

open Cluster CommonRow
variable {K : Type*} [Field K] {P Q R U V W H L T : Plane K}
    {f g A B F : K[X]} {a b u v w z J t d : K} {i j n m l k r : ℕ}


open Minors Hankel Small360

variable {s : Finset K} {r' q' : Slot s s} {p : K → K[X]} {M : ℕ → K[X]}

open Matrix

theorem anti_det (A : Matrix (Slot s s) (Slot s s) K)
    (h₁ : ∀ i j, A (.inl i) (.inr j) ≠ 0 ↔ i = j)
    (h₂ : ∀ i j, A (.inr i) (.inl j) ≠ 0 ↔ i = j)
    (h₃ : ∀ i j, A (.inr i) (.inr j) = 0) : A.det ≠ 0 := by
  let B := A.submatrix Sum.inl Sum.inl
  let u (i : ↥s) := A (.inl i) (.inr i)
  let v (i : ↥s) := A (.inr i) (.inl i)
  have he : A.submatrix id (Equiv.sumComm ↥s ↥s) =
      fromBlocks (diagonal u) B 0 (diagonal v) := by
    apply Matrix.ext
    rintro (i|i) (j|j)
    · change A (.inl i) (.inr j) = diagonal u i j
      by_cases hij : i = j
      · subst j; rw [diagonal_apply_eq]
      rw [diagonal_apply_ne _ hij]
      exact not_ne_iff.mp (fun h => hij ((h₁ _ _).mp h))
    · rfl
    · exact h₃ _ _
    change A (.inr i) (.inl j) = diagonal v i j
    by_cases hij : i = j
    · subst j; rw [diagonal_apply_eq]
    rw [diagonal_apply_ne _ hij]
    exact not_ne_iff.mp (fun h => hij ((h₂ _ _).mp h))
  have hh := congrArg Matrix.det he
  rw [det_permute',det_fromBlocks_zero₂₁,det_diagonal,det_diagonal] at hh
  exact right_ne_zero_of_mul (hh.trans_ne (mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr (fun i _ => (h₁ i i).mpr rfl))
    (Finset.prod_ne_zero_iff.mpr (fun i _ => (h₂ i i).mpr rfl))))

variable [CharZero K] [IsAlgClosed K]

theorem Model.sharp (h : Model P Q R f J a) (ht : Minors.Table P Q P 40 512 3 M) :
    Sharp (principal M 4).det 100 := by
  choose! p hp using fun z hz => h.block (h.order (z := z) hz)
  let S := f.roots.toFinset
  have hs : S.card = 2 := h.card
  let e := Fintype.equivFinOfCardEq (α := Slot S S) (show Fintype.card (Slot S S) = 3+1 by
    simp only [Slot,Fintype.card_sum,Fintype.card_coe,hs])
  obtain ⟨A,ha,u,hu,he⟩ := ht.moving e (pairBasis p S)
    (fun r => by simpa only [hs] using pairBasis_low p r)
    (pairBasis_free fun z hz => (hp z hz).1)
  let B := Matrix.of fun r q => (A r q).coeff (rise r+rise q)
  have hc (r q : Slot S S) (hv : rise r+rise q = 25) :
      B r q ≠ 0 ↔ centre r = centre q := by
    have hy := h.entry hp r q (ha r q) (le_refl _)
    exact ⟨fun hn => Classical.byContradiction fun hh => hn (hy.1 (.inr (.inr hh))),hy.2 hv hv⟩
  have hb : B.det ≠ 0 := by
    apply anti_det
    · intro i j
      exact (hc (.inl i) (.inr j) rfl).trans Subtype.val_inj
    · intro i j
      exact (hc (.inr i) (.inl j) rfl).trans Subtype.val_inj
    intro i j
    exact (h.entry hp _ _ (ha (.inr i) (.inr j)) (le_refl _)).1 (.inr (.inl rfl))
  have hx (r q : Slot S S) : At (rise r+rise q) (A r q) (B r q) := by
    have hd : X^(rise r+rise q) ∣ A r q :=
      X_pow_dvd_iff.mpr fun i hi => (h.entry hp r q (ha r q) hi.le).1 (.inl hi)
    obtain ⟨W,hW⟩ := hd
    refine ⟨W,hW,?_⟩
    rw [show B r q = (A r q).coeff (rise r+rise q) from rfl,hW,
      coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self,coeff_zero_eq_eval_zero]
  have hd := At.det (r := rise) (s := rise) hx
  have hh : (∑ r : Slot S S, rise r) = 50 := by
    rw [Fintype.sum_sum_type]
    simp [rise,hs]
  rw [hh,he] at hd
  refine Sharp.of_mul hu ⟨?_,hd.coeff.trans_ne hb⟩
  obtain ⟨D,hD,_⟩ := hd
  exact ⟨D,hD⟩

theorem Model.impossible (h : Model P Q R f J a) : False := by
  have ht : Residue.Table P Q R 40 60 7 := h.table
  choose T hT using MomentOrder.moment_table ht (by decide) (by decide)
  have hn := h.sharp (forward_table hT)
  have hs : Source (invert 7 40 P) (invert 7 60 Q) 240 360 2 :=
    ht.source h.source (by decide) (by decide) (by decide)
  exact hn.2 (Minors.ceiling ht hT (by decide) (k := 147) (by decide)
    (MomentOrder.ratio_of_source hs) (by decide)
    (I := (Fin.val : Fin 4 → ℕ)) (J := Fin.val) (d := 3)
    (fun r => by omega) (fun s => by omega)
    (i := 100) (j := 572) (by simp [Fin.sum_univ_succ]) (by decide))

theorem track22 (g : Routed P Q H z 2 3 100 20 40 10 5 1 10 4 6 ⟨100,20,[(⟨100,20,6,1,20⟩,[10])]⟩) : False := by
  obtain ⟨_,_,_,_,_,_,h⟩ := model g
  exact h.impossible

end J2.NestedSix
