module

public import J2.ThreeNinetyOne.Eleven.ShortPairRow

/-! # A common scale for two columns and two inner errors -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Short

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic
local notation "L" => Good.linear

variable {δ : K} {P Q : Polynomial (ResidueField O)}
open Tangent

variable {x : ℕ → ResidueField O}

variable {ε : K} {W : Polynomial (ResidueField O)} {N : K[X]} {β : K}

variable {s : K} {y : ℕ → ResidueField O} {S T : ResidueField O}

namespace Coarse
open Common

/-- Keep the two errors weighted by the cube of the velocity on the
same scale as the two outer columns. -/
structure Scale (O : ValuationSubring K) (r : K[X]) (v s b c d : K)
    (x y : ℕ → ResidueField O) (S T : ResidueField O) : Prop where
  first : Edge.Bound O r d x
  second : Edge.Bound O r (d*c) y
  tilt : Red O (d*v^3*s) S
  gap : Red O (d*v^3*b) T

theorem choose [IsAlgClosed K] [CharZero K] (O : ValuationSubring K) (r : K[X]) (v s b c : K) :
    ∃ d x y S T, Scale O r v s b c d x y S T ∧
      (S = 0 → T = 0 → (∀ i < 7, x i = 0) → (∀ i < 7, y i = 0) → False) := by
  let a (i : ℕ) := if i < 7 then Edge.data r i
    else if i < 14 then c*Edge.data r (i-7) else if i = 14 then v^3*s else v^3*b
  obtain ⟨d,_,hm,i,hi⟩ := weighted O (fun i : Fin 16 => a i) (fun _ => 1)
    (fun _ => Nat.one_pos) ⟨0,by norm_num [a,Edge.data]⟩
  let p (j : Fin 16) : O := ⟨a j*d^1,hm j⟩
  let q (j : ℕ) := if hj : j < 16 then residue O (p ⟨j,hj⟩) else 0
  have hq (j : ℕ) (hj : j < 16) : Red O (d*a j) (q j) :=
    ⟨p ⟨j,hj⟩,by simp [p,mul_comm],by simp [q,hj]⟩
  refine ⟨d,q,fun j => q (j+7),q 14,q 15,⟨⟨?_⟩,⟨?_⟩,?_,?_⟩,?_⟩
  · intro j hj
    simpa [a,hj] using hq j (by omega)
  · intro j hj
    simpa [a,mul_assoc,show j+7 < 14 by omega] using hq (j+7) (by omega)
  · rw [mul_assoc]; exact hq 14 (by decide)
  · rw [mul_assoc]; exact hq 15 (by decide)
  intro h₀ h₁ hx hy
  have hu : q i ≠ 0 := by
    have he : p i = 1 := Subtype.ext hi
    simp [q,i.isLt,he]
  apply hu
  by_cases hj : i.val < 7
  · exact hx _ hj
  by_cases hk : i.val < 14
  · simpa [Nat.sub_add_cancel (show 7 ≤ i.val by omega)] using hy (i-7) (by omega)
  rcases (show i.val = 14 ∨ i.val = 15 by omega) with hm|hm
  · rwa [hm]
  rwa [hm]

def leading (s t : K) : ℕ → K
  | 2 => 3*(s-t)
  | 3 => 3*s-2*t
  | 4 => t
  | _ => 0

theorem small_row (hs : Red O s 0) (hb : Red O b 0)
    (ht : Red O (d*v^3*s) S) (hg : Red O (d*v^3*b) T) (hi : i < 7) :
    Red O (d*v^3*PairRow.small s b i) (leading S T i) := by
  interval_cases i
  · simpa [PairRow.small,leading] using Red.zero O
  · simpa [PairRow.small,leading] using Red.zero O
  · convert (Red.ofNat O 3).mul (ht.sub hg) using 1
    · rw [PairRow.small]; ring
    rfl
  · have hh := ((((((Red.ofNat O 2).mul ht).mul (hs.pow 2)).sub
      (((Red.ofNat O 2).mul ht).mul hs)).sub (((Red.ofNat O 2).mul ht).mul hb)).add
      ((Red.ofNat O 3).mul ht)).sub ((Red.ofNat O 2).mul hg)
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,sub_zero,zero_add] at hh
    convert hh using 1
    · rw [PairRow.small]; ring
    rfl
  · have hh := hg.mul (((Red.one O).add hs).pow 2)
    simp only [add_zero,one_pow,mul_one] at hh
    convert hh using 1
    · rw [PairRow.small]; ring
    rfl
  all_goals simpa [PairRow.small,leading] using Red.zero O

end Coarse

end Short

end J2.ThreeNinetyOne.Eleven
