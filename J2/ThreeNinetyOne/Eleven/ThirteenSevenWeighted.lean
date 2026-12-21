module

public import J2.ThreeNinetyOne.Eleven.ThirteenSevenPoint

/-! # Simultaneous weighted scaling of both reciprocal multipliers and the root -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Check.Packed
namespace Seven

variable {δ : K} {ξ : Point K} {η : Point (ResidueField O)}
    {γ : Mode} {x : ℕ → ResidueField O}

def raw (h : K[X]) (ξ : Point K) (r v : K) (i : ℕ) :=
  if i = 49 then ξ.j else if i = 50 then ξ.k else if i = 51 then v else
  if 8 ≤ i then gap h ξ i else
  match i with
  | 0 => 7
  | 1 => r
  | 2 => ξ.s
  | 3 => ξ.t
  | 4 => ξ.a
  | 5 => ξ.b
  | 6 => ξ.c
  | _ => gap h ξ 6

def degree (i : ℕ) :=
  if 2 ≤ i ∧ i < 4 then 3 else if i = 4 then 4 else if i = 5 then 5
  else if i = 6 ∨ 49 ≤ i then 6 else 21

def tuple (x : ℕ → K) : Point K := ⟨x 2,x 3,x 4,x 5,x 6,x 49,x 50⟩

structure Scaled (O : ValuationSubring K) (h : K[X]) (ξ : Point K) (r v δ : K)
    (x : ℕ → ResidueField O) : Prop where
  control : Control O ξ δ (tuple x)
  seven : Red O (δ^21*7) (x 0)
  pole : Red O (δ^21*r) (x 1)
  sixth : Red O (δ^21*gap h ξ 6) (x 7)
  others : ∀ j, 8 ≤ j → j < 49 → Red O (δ^21*gap h ξ j) (x j)
  other : Red O (δ^6*v) (x 51)
  active : ∃ i < 52, x i ≠ 0

variable [CharP (ResidueField O) 7]

theorem raw_small (hh : Match (Red O) 55 h.coeff (shape (ResidueField O)))
    (hs : ξ.Small O) (hr : Red O u 0) (hv : Red O v 0) (hi : i < 52) : Red O (raw h ξ u v i) 0 := by
  by_cases hlt : i < 49
  case neg =>
    obtain ⟨_,_,_,_,_,hj,hk⟩ := hs
    interval_cases i <;> first | exact hj | exact hk | exact hv
  by_cases ht : 8 ≤ i
  · simpa only [raw,ite_eq_right (by omega : i ≠ 49),ite_eq_right (by omega : i ≠ 50),
       ite_eq_right (by omega : i ≠ 51),ite_eq_left ht] using gap_small hs hh hlt
  have hg := gap_small hs hh (by decide : 6 < 49)
  have h₇ : (7:ResidueField O) = 0 := CharP.cast_eq_zero _ 7
  have h7 : Red O (7:K) 0 := by simpa only [Nat.cast_ofNat,h₇] using Red.ofNat O 7
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_,_⟩ := hs
  interval_cases i <;> simp only [raw,Nat.reduceLeDiff,Nat.reduceEqDiff,↓reduceIte] <;> assumption

theorem scale [CharZero K] [IsAlgClosed K] (hh : Match (Red O) 55 h.coeff (shape (ResidueField O)))
    (hs : ξ.Small O) (hr : Red O u 0) (hv : Red O v 0) : ∃ δ x, Scaled O h ξ u v δ x := by
  let w (i : Fin 52) := raw h ξ u v i
  have hw : w 0 ≠ 0 := by change (7:K) ≠ 0; norm_num
  have hd (i : Fin 52) : 0 < degree i := by unfold degree; split_ifs <;> decide
  obtain ⟨δ,hδ,hm,i,hi⟩ := weighted O w (fun i => degree i) hd ⟨0,hw⟩
  have hδ' : δ ∉ O := by
    intro ht
    obtain ⟨A,hA⟩ := Red.exists_of_mem ht
    have he := (raw_small hh hs hr hv i.isLt).mul (hA.pow (degree i))
    exact zero_ne_one (α:=ResidueField O) (by simpa only [zero_mul] using he.eq (Red.one O) hi)
  let W (j : Fin 52) : O := ⟨w j*δ^degree j,hm j⟩
  let x (j : ℕ) := if hj : j < 52 then residue O (W ⟨j,hj⟩) else 0
  have he (j : ℕ) (hj : j < 52) : Red O (δ^degree j*raw h ξ u v j) (x j) :=
    ⟨W ⟨j,hj⟩,mul_comm _ _,by simp [x,hj]⟩
  refine ⟨δ,x,⟨hδ,Red.reciprocal hδ',he 2 (by decide),he 3 (by decide),he 4 (by decide),
    he 5 (by decide),he 6 (by decide),he 49 (by decide),he 50 (by decide)⟩,
    he 0 (by decide),he 1 (by decide),he 7 (by decide),?_,he 51 (by decide),i,i.isLt,?_⟩
  · intro j hj hk
    have hw : degree j = 21 := by unfold degree; split_ifs <;> omega
    simpa only [hw,raw,ite_eq_right (by omega : j ≠ 49),ite_eq_right (by omega : j ≠ 50),
      ite_eq_right (by omega : j ≠ 51),ite_eq_left hj] using he j (by omega)
  simp [x,i.isLt,show W i = 1 from Subtype.ext hi]

end Seven

end Thirteen

end J2.ThreeNinetyOne.Eleven
