module

public import J2.ThreeNinetyOne.Eleven.SepticProjection

/-! # Coefficient operations for the extended columns and leading corrections -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Good IsLocalRing

namespace Tangent

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

variable {R S : Type*} [NatCast R] [Add R] [Sub R] [Mul R]
  [NatCast S] [Add S] [Sub S] [Mul S]

namespace Rules

variable {P : R → S → Prop} {r l : ℕ → R} {s o : ℕ → S}
  {a b c d e : R} {A B C D E : S} (T : Rules P)

include T

open Septic.Joint

theorem extra2 (hr : Match P 55 r s) : Match P 16 (high2 r) (high2 s) := by
  intro i hi
  apply T.sum
  intro j hj
  exact T.mul (hr j (by omega)) (T.sub
    (T.times (T.sixth hr) (T.derivative hr) (39+(i-j)) (by omega))
    (T.mul (T.num j) (T.times (T.sixth hr) hr _ (by omega))))

theorem extra3 (hr : Match P 55 r s) : Match P 15 (high3 r) (high3 s) := by
  intro i hi
  apply T.sum
  intro j hj
  exact T.mul (T.mul (T.sub (T.num (34+(i-j))) (T.num (6*j))) (hr j (by omega)))
    (T.sixth hr _ (by omega))


theorem leading2 (ha : P a A) (hb : P b B) (hc : P c C) (i : ℕ) :
    P (lead2 a b c i) (lead2 A B C i) := by
  rcases i with _|(_|(_|i)) <;> simp only [lead2] <;>
    repeat' first | exact ha | exact hb | exact hc | apply T.add | apply T.mul | apply T.num

theorem leading3 (ha : P a A) (hb : P b B) (hc : P c C) (i : ℕ) :
    P (lead3 a b c i) (lead3 A B C i) := by
  rcases i with _|(_|(_|i)) <;> simp only [lead3] <;>
    repeat' first | exact ha | exact hb | exact hc | apply T.add | apply T.mul | apply T.num

theorem repeatHead (ha : P a A) (hr : ∀ i, P (r i) (s i)) (i : ℕ) :
    P (spread a r i) (spread A s i) := by
  unfold spread
  split
  · exact hr _
  split
  · exact T.mul (T.num 6) (hr _)
  split
  · exact T.mul (T.add (T.num 1) ha) (hr _)
  exact T.num 0

theorem remainder2 (hr : Match P 55 r s) (ha : P a A) (hd : P d D)
    (hb : P b B) (hc : P c C) :
    Match P 16 (clean2 r a d b c) (clean2 s A D B C) := by
  intro i hi
  exact T.sub (T.second (by decide) hr (T.num 1) hb hc (2+i) (by omega))
    (T.mul (T.num _) (T.repeatHead hd (T.leading2 ha hb hc) i))

theorem remainder3 (hr : Match P 55 r s) (ha : P a A) (hd : P d D)
    (hb : P b B) (hc : P c C) :
    Match P 15 (clean3 r a d b c) (clean3 s A D B C) := by
  intro i hi
  exact T.sub (T.third (by decide) hr (T.num 1) hb hc (3+i) (by omega))
    (T.mul (T.num _) (T.repeatHead hd (T.leading3 ha hb hc) i))

end Rules

end Tangent

end J2.ThreeNinetyOne.Eleven
