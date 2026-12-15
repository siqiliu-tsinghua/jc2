module

public import J2.SevenGap.First
public import J2.SevenGap.Input
public import J2.SevenGap.Ten

/-! # Two tracks of degree 180 against 300 with an intermediate triple -/

@[expose] public section
noncomputable section
namespace J2.ThreeHundred
open Polynomial Poles Residue Sieve SevenGap

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem second (g : Routed P Q H z 3 5 45 15 30 12 3 1 6 2 10
    ⟨45,15,[(⟨45,15,5,1,15⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,t,s,hn,ht⟩ := UnitGap.point hp.head (i := 3) (by simp)
  have hh : 15 = 12+1*l := s.rise
  have hl : l = 3 := by omega
  subst l
  change PositiveSide P Q L 3 5 60 45 15 30 12 5 1 3 30 4 at s
  obtain ⟨U,V,J,h,hf⟩ := input (d := 2) g.toBranch s (.inr rfl) hn ht
  obtain ⟨T,_,ho,hz,hm⟩ := g.forward
  rw [show (Sieve.Edge.mk 30 12 3 1 6 2 10).corners 3 5 = [(0,[10])] by decide +kernel,
    List.mem_singleton,Prod.mk.injEq] at hm
  have hd : T.natDegree = 10 := by rw [← Opposite.masses_total,hm.2]; rfl
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 = 2 := by
    rw [GD.unit_order g.col_ne,g.toBranch.column_mass ho,hd]
  have ha := pow_ne_zero 3 g.root_ne
  have h₁ : (GD.unitLeading (col H)).rootMultiplicity (z^3) = 10 := by
    rw [GD.unit_order g.col_ne,g.toBranch.orbit_order ho ha,pow_one,hz]
  rw [two_roots hf.monic ha hf.degree h₀ h₁] at hf
  apply ten hf ha
  intro he j hj
  refine h.transfer (by omega) (by decide) rfl ?_
  intro q hq p hp v hv
  rw [show q = 0 by omega,pow_zero,one_mul] at hv
  exact he p hp v hv

theorem third (g : Routed P Q H z 3 5 45 15 33 12 3 1 3 2 7
    ⟨45,15,[(⟨45,15,4,1,15⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,t,s,hn,ht⟩ := UnitGap.point hp.head (i := 3) (by simp)
  have hh : 15 = 12+1*l := s.rise
  have hl : l = 3 := by omega
  subst l
  change PositiveSide P Q L 3 5 60 45 15 33 12 4 1 3 15 3 at s
  obtain ⟨U,V,J,h,hf⟩ := input (d := 1) g.toBranch s (.inl rfl) hn ht
  have hc : Isolated 12 (innerP 1 U) (innerQ 1 V) (GD.unitLeading (col H)) J (z^3) := by
    refine ⟨hf,?_,?_⟩
    · obtain ⟨_,_,ho,hz⟩ := g.toBranch.positions
      rw [GD.unit_order g.col_ne,g.toBranch.orbit_order ho (pow_ne_zero 3 g.root_ne),pow_one,hz]
    intro t ht
    rw [GD.unit_order g.col_ne]
    exact g.toBranch.other_orders (by decide) (by decide +kernel) _ ht
  refine hc.exclude (by decide) (fun j hj => h.transfer hj (by decide) rfl ?_)
  intro q hq p hp v hv
  exact hc.early (by decide) (by omega) hv

end J2.ThreeHundred
