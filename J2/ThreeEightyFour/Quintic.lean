module

public import J2.ThreeEightyFour.QuinticKernel
import J2.ThreeEightyFour.QuinticMatrix1
import J2.ThreeEightyFour.QuinticMatrix3
import J2.ThreeEightyFour.QuinticMatrix5
import J2.ThreeEightyFour.QuinticMatrix7
import J2.ThreeEightyFour.QuinticMatrix9

/-! # Exclusion of the single quintuple point, track 11 at degree 384 -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W : Plane K} {z w a b J : K} {f : K[X]}

namespace Quintic
open Linear IsLocalRing

omit [CharZero K] in
theorem exclude43 [CharP K 43] {n : ℕ} {G t u p q r s : K[X]}
    (ho : n%2 = 1) (hn : n ≤ 9) (h : Profile f G t u) (l : Layer n f G t u p q r s) :
    False := by
  obtain ⟨d,hd,he⟩ := h.normalize
  apply Linear.injective (h.resize hd) (l.resize hd) he
  have hi : n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 9 := by omega
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact Order1.full
  · exact Order3.full
  · exact Order5.full
  · exact Order7.full
  · exact Order9.full

theorem Board.exclude (h : Board P Q J) : False := by
  apply h.finish
  intro n f G t u p q r s ho hn h₀ h₁
  obtain ⟨A,hA⟩ := Good.over_prime K (by decide : Nat.Prime 43)
  let : IsAlgClosed (ResidueField A) := Good.closed_residue A
  obtain ⟨_,_,_,_,_,_,_,_,hh,ll⟩ := specialize A h₀ h₁
  exact exclude43 ho hn hh ll

end Quintic

theorem track11 (g : Routed P Q H z 5 6 56 8 56 8 8 1 8 7 5 ⟨56,8,[]⟩) : False := by
  obtain ⟨_,_,_,_,h⟩ := Quintic.reduce g.toBranch
  obtain ⟨_,_,_,hb⟩ := h.board
  exact hb.exclude

end J2.ThreeEightyFour
