module

public import J2.Eight360.Links
public import J2.Eight360.Marked
public import J2.Eight360.Light
public import J2.Eight360.Short
public import J2.Eight360.Chain
public import J2.Eight360.Direct
public import J2.Eight360.Trio
public import J2.Eight360.Balanced

/-! # Degree 360 with an octuple root on the slope-three side -/

@[expose] public section
noncomputable section
namespace J2.Eight360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}

theorem track91 (g : Routed P Q H z 2 3 90 30 78 27 3 1 3 2 8
    ⟨90,30,[(⟨90,30,4,1,30⟩,[3])]⟩) : False := by
  have h := g.toBranch
  obtain ⟨U,V,J,α,β,t⟩ := relay g
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hc := h.corners ho hz
  rw [show (Sieve.Edge.mk 78 27 3 1 3 2 8).corners 2 3 =
      [(0,[8,8,1,1,1,1,1,1,1,1,1,1]),(0,[8,8,8,1,1])] by decide +kernel,
    List.mem_cons,List.mem_singleton,Prod.mk.injEq,Prod.mk.injEq] at hc
  obtain ⟨hp,hl⟩ := Cover.positive_zero h
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 = 1 := by omega
  exact Octuple.classify_by t.inner.monic.ne_zero (h.column_positions ho) h₀
    (hc.imp And.right And.right)
    (fun hne ha hb hr => t.pair ⟨h₀,hne,ha,hb,hr⟩) t.triple

end J2.Eight360
