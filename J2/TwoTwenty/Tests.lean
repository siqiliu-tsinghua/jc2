module

public import J2.TwoTwenty.Tail

/-! # Sufficiency of four finite tests over arbitrary fields of characteristic 31 -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Polynomial IsLocalRing

universe u

structure Tests (E : Type*) [Field E] : Prop extends Ordinary E where
  exceptional : ∀ q : Polynomial E, Direction q →
    Possible ((1+X:Polynomial E)^25).coeff ((1+X)^25*q).coeff → False

theorem exclude_using {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K} (h : Branch P Q H z 55 3 4 45 10 5 1 5 4 9)
    (prove : ∀ (E : Type u) [Field E] [CharP E 31], Tests E) : False := by
  obtain ⟨A,hA⟩ := Good.over_prime K (by decide : Nat.Prime 31)
  let E := AlgebraicClosure (ResidueField A)
  let φ := (algebraMap (ResidueField A) E).comp (residue A)
  have ht := prove E
  obtain ⟨_,_,_,hm,hc⟩ := branch_model h φ
  obtain ⟨_,_,_,hn⟩ := hm.exception ht.toOrdinary hc
  obtain ⟨q,hq,hs⟩ := hn.exceptional
  exact ht.exceptional q hq hs

end J2.TwoTwenty
