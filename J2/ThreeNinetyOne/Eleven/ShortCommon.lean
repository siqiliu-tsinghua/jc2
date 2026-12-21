module

public import J2.ThreeNinetyOne.Eleven.ShortGraded
public import J2.ThreeNinetyOne.Eleven.ShortRestore

/-! # Simultaneous bounds on both columns at weight five -/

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

variable {ε : K} {W : Polynomial (ResidueField O)}

variable {y : ℕ → ResidueField O} {T : ResidueField O}

/-- A common bound for the two proportional columns including the
constant times the outer column. The constant need not be integral. -/
structure Common (O : ValuationSubring K) (r : K[X]) (c ε d : K)
    (x y : ℕ → ResidueField O) (T : ResidueField O) : Prop where
  fifth : Red O (d*ε⁻¹^5) T
  first : Edge.Bound O r d x
  second : Edge.Bound O r (d*c) y

theorem common [IsAlgClosed K] (O : ValuationSubring K) (r : K[X]) (c : K) (hn : ε ≠ 0) :
    ∃ d x y T, Common O r c ε d x y T ∧
      (T = 0 → (∀ i < 7, x i = 0) → (∀ i < 7, y i = 0) → False) := by
  let a (i : ℕ) := if i < 7 then Edge.data r i
    else if i < 14 then c*Edge.data r (i-7) else ε⁻¹^5
  obtain ⟨d,_,hm,i,hi⟩ := weighted O (fun i : Fin 15 => a i) (fun _ => 1)
    (fun _ => Nat.one_pos) ⟨14,by simpa [a] using pow_ne_zero 5 (inv_ne_zero hn)⟩
  let p (j : Fin 15) : O := ⟨a j*d^1,hm j⟩
  let q (j : ℕ) := if hj : j < 15 then residue O (p ⟨j,hj⟩) else 0
  have hq (j : ℕ) (hj : j < 15) : Red O (d*a j) (q j) :=
    ⟨p ⟨j,hj⟩,by simp [p,mul_comm],by simp [q,hj]⟩
  refine ⟨d,q,fun j => q (j+7),q 14,⟨hq 14 (by decide),⟨?_⟩,⟨?_⟩⟩,?_⟩
  · intro j hj
    simpa [a,hj] using hq j (by omega)
  · intro j hj
    simpa [a,mul_assoc,show j+7 < 14 by omega] using hq (j+7) (by omega)
  intro h₀ hx hy
  have hu : q i ≠ 0 := by
    have he : p i = 1 := Subtype.ext hi
    simp [q,i.isLt,he]
  apply hu
  by_cases hj : i.val < 7
  · exact hx _ hj
  by_cases hk : i.val < 14
  · simpa [Nat.sub_add_cancel (show 7 ≤ i.val by omega)] using hy (i-7) (by omega)
  rwa [show i.val=14 by omega]

namespace Common

variable (s : Common O r c ε d x y T)
include s

theorem slope (hi : i < 7) (hj : j < 7) : x i*y j = x j*y i :=
  ((s.first.scaled _ hi).mul (s.second.scaled _ hj)).eq
    ((s.first.scaled _ hj).mul (s.second.scaled _ hi)) (by ring)

theorem little (hn : ε ≠ 0) (ha : Red O (ε^5*a) A) : Red O (d*a) (T*A) := by
  convert s.fifth.mul ha using 1
  rw [inv_pow]
  field_simp

theorem seven (fr : Frame O f g δ P Q D) (sc : Zoom O δ v z ε B V Z) :
    Red O (d*7) 0 := by
  simpa using s.little sc.nz (sc.seven fr (by decide : 5 < 21))

theorem zero (fr : Frame O f g δ P Q D) (sc : Zoom O δ v z ε B V Z) : x 0 = 0 :=
  (s.first.scaled 0 (by decide)).eq (s.seven fr sc) rfl

theorem rest (sc : Zoom O δ v z ε B V Z) (hi : 5 < i) (ha : Weight O ε i a A) :
    Red O (d*a) 0 := tail_zero sc.nz sc.small s.fifth ha.red hi

end Common

end Short

end J2.ThreeNinetyOne.Eleven
