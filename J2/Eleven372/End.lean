module

public import J2.Eleven372.Conflict
public import J2.Eleven372.Endpoints

/-!
# Excluding the 3:4 track with elevenfold roots at degree 372

With the two heavy points at 0 and 1, put F = Y(Y−1) and M = F + aY + b.
Subtracting seven binomial terms from the clock gives a quintic.
Reduction of this quintic at 19 makes a, b, a+b units and gives
(a+b)⁷ + b⁷ = 0 in the residue field.

First compare the two angular amplitudes at order three. Their sum survives,
so a horizontal degree bound follows after polynomial shears. At order four
the weight F³ has degree six and its total moment must vanish. Its two local
values involve the first variation of the elevenfold angle. Comparing their
nineteenth powers now forces 7a = 0 in the same characteristic.
-/

@[expose] public section
noncomputable section
namespace J2.Eleven372
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H T U V W : Plane K} {z w a b J u L v t : K} {f g M F A B G : K[X]}
    {i j k d n : ℕ}

theorem Pair.survives (h : Pair P Q f J a b) (hr : Piece P Q T R 72 40) :
    entry R 3 71 ≠ 0 := by
  intro he
  obtain ⟨D,hD⟩ := Good.over_prime K (by decide : Nat.Prime 19)
  obtain ⟨p,q,ha,hb,_,hq,_,hs⟩ := h.project D
  obtain ⟨m,n,hm,hn,v,h₀,h₁⟩ := h.third D hr he
  exact compare_third hq hs hm hn ha hb h₀ h₁

theorem Pair.incompatible (t : Pair P Q f J a b)
    (hp : Vanishing P (y K^3*(y K-1)^3*Q)) : False := by
  obtain ⟨D,hD⟩ := Good.over_prime K (by decide : Nat.Prime 19)
  obtain ⟨p,q,ha,hb,h₁,h₂,_,hs⟩ := t.project D
  obtain ⟨v,w₀,w₁,h₀,h₃,hw,hv⟩ := t.fourth D hp
  exact compare_fourth h₁ h₂ hs ha hb h₀ h₃ hw hv

theorem Pair.exclude (h : Pair P Q f J a b) (d : Poles.Data 3 4 3 2 24 4 P Q R f J) : False := by
  have hz := h.zero
  obtain ⟨U,V,W,g,hp,_⟩ := d.bounds_of_residue (p := 7) (z := 0) (by decide) (by decide)
    (by decide) (by decide) rfl (by omega) (by omega) (h.survives (d.table.forward 40))
  have t : Pair U V f J a b := ⟨g.toFace,h.zero,h.one,h.simple,h.factor,h.nz,h.unit⟩
  exact t.incompatible (Vanishing.cubic fun _ hj => t.test g hp hj)

theorem exclude (g : Routed P Q H z 3 4 69 24 69 24 3 1 3 2 11 ⟨69,3,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,_,_,h,d⟩ := input g
  exact h.exclude d

end J2.Eleven372
