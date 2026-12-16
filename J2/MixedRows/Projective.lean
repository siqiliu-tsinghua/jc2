module

public import J2.MixedRows.Reduction

/-! # A simultaneous scale for both complete outputs and the first eleven companion rows -/

@[expose] public section
noncomputable section
namespace J2.MixedRows
open Polynomial Fold Good IsLocalRing

variable {K : Type*} [Field K] {T U : Board K} {f : K[X]} {b t u z : K}
    {r k m n : ℕ}
variable {O : ValuationSubring K} {a : K}

instance (r m : ℕ) : Decidable (Low r m) := by unfold Low; infer_instance

abbrev Slot := Fin 11 × Fin 17 × Fin 72

def order (i : Slot) := i.2.2.val+1

def sample (T : Board K) (i : Slot) :=
  if Low i.1.val (order i) then T i.1.val i.2.1.val (order i) else 0

theorem by_order (d : K) (T : Board K) (r k m : ℕ) :
    stretch 1 1 d T r k m = T r k m*d^m := by
  simp [stretch,scale,factor]

theorem Sheet.projective [IsAlgClosed K] [CharP (ResidueField O) 103]
    (h : Sheet T (angle a) 1) (ha : Red O a 40) :
    ∃ U V, Sheet U (angle a) 1 ∧ RedBoard O U V ∧ Reduced V := by
  have hn : ∃ i, sample T i ≠ 0 := ⟨(0,0,5),h.jn⟩
  obtain ⟨d,hd,hg,i,hi⟩ := weighted O (sample T) order (fun i => Nat.succ_pos _) hn
  let W := MixedRows.stretch 1 1 d T
  have hw : Sheet W (angle a) 1 := by
    simpa only [adjust,one_pow,map_one,one_mul,comp_X] using
      h.stretch one_ne_zero one_ne_zero hd
  have h₀ := (hw.initial ha).all hw.toRows
  have hint (r k m : ℕ) (hm : Low r m) : W r k m ∈ O := by
    by_cases hn : W r k m = 0
    · rw [hn]; exact zero_mem _
    have ⟨hr,hk,hj⟩ := bounds hm (hw.sparse r k m hm hn)
    cases m with
    | zero => exact (h₀ r k).mem
    | succ m =>
      let j : Slot := (⟨r,by omega⟩,⟨k,by omega⟩,⟨m,by omega⟩)
      have hl : Low j.1.val (order j) := hm
      have he := hg j
      rw [sample,ite_eq_left hl] at he
      rw [show W r k (m+1) = _ from by_order d T r k (m+1)]
      exact he
  let V : Board (ResidueField O) := fun r k m =>
    if hm : Low r m then residue O ⟨W r k m,hint r k m hm⟩ else 0
  have hv : RedBoard O W V := by
    intro r k m hm
    rw [show V r k m = _ from dite_eq_left hm]
    exact ⟨_,rfl,rfl⟩
  refine ⟨W,V,hw,hv,hw.reduce hv,fun r k => (hv _ _ _ (fun _ => by decide)).unique (h₀ r k),
    i.1.val,i.2.1.val,order i,Nat.succ_pos _,?_⟩
  unfold sample at hi
  split at hi
  · rename_i hh
    refine ⟨hh,?_⟩
    have ht := hv i.1.val i.2.1.val (order i) hh
    rw [show W _ _ _ = _ from by_order d T _ _ _,hi] at ht
    exact (ht.unique (Red.one _)).trans_ne one_ne_zero
  simp at hi

end J2.MixedRows
