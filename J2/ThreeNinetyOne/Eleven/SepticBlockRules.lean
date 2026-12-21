module

public import J2.ThreeNinetyOne.Eleven.SepticBlock

/-! # Propagation of the higher-order reference through the common matrix -/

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

open Septic.Block

theorem blockPower (ha : P a A) (j : ℕ) : P (Septic.Block.power a j) (Septic.Block.power A j) := by
  induction j with
  | zero => exact T.num 1
  | succ _ ih => exact T.mul ih ha

theorem blockSource (hr : Match P 55 r s) (ha : P a A) (hb : P b B) (hc : P c C)
    (hi : i < 16) : P (source r a b c i) (source s A B C i) := by
  exact T.sub (T.second (by decide) hr (T.num 1) hb hc _ (by omega))
    (T.mul (T.mul (T.num _) (T.blockPower ha 5)) (T.extra2 hr i hi))

theorem block (hr : Match P 55 r s) (ha : P a A) (hb : P b B) (hc : P c C)
    (hd : P d D) (he : P e E) (hl : ∀ i, 53 ≤ i → i < 56 → P (l i) (o i)) :
    Match P 104 (equations r a b c d e l) (equations s A B C D E o) := by
  intro i hi
  unfold equations
  split
  · exact T.fourth hr _ (by omega)
  split
  · unfold adjust
    dsimp only
    split
    · exact T.times (T.fourth hr) hr _ (by omega)
    exact T.sub (T.times (T.fourth hr) hr _ (by omega))
      (T.mul (T.mul (T.num _) (T.blockPower ha _)) (T.times (T.fourth hr) hr _ (by omega)))
  split
  · exact hl _ (by omega) (by omega)
  split
  · exact T.mean (fun j hj => hr j (by omega)) (T.num 1) hb hc
  split
  · exact T.mul ha (T.blockSource hr ha hb hc (by decide))
  split
  · exact T.sub (T.mul (T.num 6) (T.sub (T.sub (T.blockSource hr ha hb hc (by omega))
      (T.mul (T.num _) (T.blockSource hr ha hb hc (by decide))))
      (T.mul (T.mul (T.num _) (T.num _)) hd))) (T.mul (T.num _) he)
  split
  · exact T.mul (T.num 2) (T.sub (T.third (by decide) hr (T.num 1) hb hc _ (by omega))
      (T.mul (T.num _) (T.add
        (T.add (T.mul (T.mul (T.num 7) (T.blockPower ha 5)) (T.num _))
          (T.mul (T.mul (T.num 7) (T.blockPower ha 6)) (T.num _)))
        (T.mul (T.num _) hd))))
  exact T.sub (T.extra3 hr _ (by omega)) (T.mul (T.num _) hd)

end Rules

end Tangent

end J2.ThreeNinetyOne.Eleven
