module

public import J2.Twenty345.Third

/-! # The fourth, fifth and tenth Hankel determinants -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Minors Poles Residue MomentOrder
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f A : K[X]} {T : ℕ → Plane K}
    {s : Finset K} {m : K → ℕ} {u c : K}

namespace Input
variable (h : Input P Q R f J)
include h

theorem marked : ∃ α, Marks P Q f (group f 3) (group f 3) α := by
  obtain ⟨α,b⟩ := h.marks
  rw [Finset.card_eq_zero.mp h.profile.2,Finset.union_empty] at b
  exact ⟨_,b⟩

theorem fourth (ht : Moments P Q T) :
    ∃ b : K, b ≠ 0 ∧ principalDet (forward T 40) 4 = C b*X^24 := by
  obtain ⟨a,ha,he⟩ := h.third ht
  let A := principal (forward T 40) 4
  have hv := Matrix.det_permute' Fin.revPerm A
  have hl : (A.submatrix id Fin.revPerm).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    change forward T 40 (i.val+(Fin.rev j).val) = 0
    rw [Fin.val_rev]
    exact h.lower_zero ht (by omega)
  have hd (i : Fin 4) : A.submatrix id Fin.revPerm i i = C a*X^6 := by
    change forward T 40 (i.val+(Fin.rev i).val) = _
    rw [Fin.val_rev,show i.val+(4-(i.val+1)) = 3 by omega]
    exact he
  rw [Matrix.det_of_isLowerTriangular _ hl] at hv
  simp only [hd,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow,← pow_mul,
    ← map_pow] at hv
  change ∃ b : K, b ≠ 0 ∧ A.det = C b*X^24
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := 4))) with hu|hu
  · exact ⟨a^4,pow_ne_zero _ ha,by simpa [hu] using hv.symm⟩
  exact ⟨-(a^4),neg_ne_zero.mpr (pow_ne_zero _ ha),by simpa [hu] using congrArg Neg.neg hv.symm⟩

theorem fifth (ht : Moments P Q T) : Sharp (principalDet (forward T 40) 5) 30 := by
  obtain ⟨α,b⟩ := h.marked
  let s := group f 3
  let W (i : ↥s) := lines α (s.erase i.val)
  have hs : s.card = 5 := h.profile.1
  let e := Fintype.equivFinOfCardEq (α := ↥s) (show Fintype.card ↥s = 4+1 by simpa using hs)
  have hf : FreeBorder W := by
    intro v hv i
    simp only [W,lines_border] at hv
    have hx := sum_values s v i
    rw [hv,eval_zero] at hx
    exact (mul_eq_zero.mp hx.symm).resolve_right (nodes_eval (by simp))
  refine (forward_table (N := 128) ht).diagonal e W ?_ hf (fun _ => 6)
    (by simp [hs]) ?_
  · intro i
    apply (lines_bound α (s.erase i.val)).mono
    rw [Finset.card_erase_of_mem i.property,hs]
    decide
  intro i j g hg k hk
  have he := b.diagonal h (.inl i) (.inl j) g hg k
  simpa [step,i.property,j.property,hk] using he

theorem tenth (ht : Moments P Q T) :
    Sharp (principalDet (forward T 40) 10) 75 ∧
    (principalDet (forward T 40) 10).natDegree = 75 := h.ten ht h.profile.1 h.profile.2

end Input

end J2.Twenty345
