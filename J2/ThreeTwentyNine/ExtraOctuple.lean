module

public import J2.ExtraOctuple.Pair
public import J2.ExtraOctuple.Mother
public import J2.Octuple.Finish
public import J2.TripleClock.Finish

/-! # The two or three eightfold positions with extra horizontal mass -/

@[expose] public section
noncomputable section
namespace J2.ThreeTwentyNine
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}

theorem extraOctuple (g : Routed P Q H z 2 3 81 27 78 27 3 1 3 2 8 ⟨78,3,[]⟩) : False := by
  have h := g.toBranch
  obtain ⟨_,_,_,_,_,t⟩ := ExtraOctuple.input g
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hc := h.corners ho hz
  rw [show (Sieve.Edge.mk 78 27 3 1 3 2 8).corners 2 3 =
      [(0,[8,8,1,1,1,1,1,1,1,1,1,1]),(0,[8,8,8,1,1])] by decide +kernel,
    List.mem_cons,List.mem_singleton,Prod.mk.injEq,Prod.mk.injEq] at hc
  obtain ⟨hp,hl⟩ := Cover.positive_zero h
  apply Octuple.classify_by t.face.monic.ne_zero (h.column_positions ho) (by omega)
    (hc.imp And.right And.right) t.pair
  intro a b c s
  obtain ⟨_,_,_,_,_,_,_,hn,hm⟩ := t.model s
  exact hm.impossible hn

end J2.ThreeTwentyNine
