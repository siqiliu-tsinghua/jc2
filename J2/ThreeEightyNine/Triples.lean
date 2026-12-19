module

public import J2.ThreeEightyNine.Mother
public import J2.ThreeEightyNine.Weights
public import J2.Cover.Full
public import J2.Cover.Orbit

/-! # Exclusion of the second path at 385 -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

open scoped Classical
open Triples

theorem track2 (g : Routed P Q H z 5 7 45 10 45 10 5 1 5 4 3 ⟨45,5,[]⟩) : False := by
  let f := GD.unitLeading (col H)
  have h := g.toBranch
  obtain ⟨L,_,ho,hz⟩ := h.positions
  have hh := h.column_positions ho
  have h₀ : f.rootMultiplicity 0 = 1 := by
    obtain ⟨ha,hb⟩ := Cover.positive_zero h
    unfold f
    omega
  have hs : Simple f := by
    have hc : ((Sieve.Edge.mk 45 10 5 1 5 4 3).corners 5 7).all
        (fun t => t.2.all (fun i => decide (i = 3 ∨ i ≤ 1))) = true := by decide +kernel
    intro x hx
    by_cases hn : x = 0
    · rw [hn,h₀]
    unfold f at hx ⊢
    rw [hh.order hn] at hx ⊢
    by_contra! he
    have hl := List.all_eq_true.mp hc _ (h.corners ho hz)
    exact he.not_ge ((of_decide_eq_true (List.all_eq_true.mp hl _
      ((Opposite.masses_mem L).mpr ⟨_,(GD.root_mem hh.ne).mpr (by omega),rfl⟩))).resolve_left hx)
  obtain ⟨x,_,hx,_⟩ := Cover.orbit h
  have hn : (group f 3).Nonempty := ⟨x,(mem_group (by decide)).mpr (hx x rfl)⟩
  obtain ⟨_,_,_,_,d,_,_⟩ := Cover.full h (γ := 6) rfl rfl
  obtain ⟨hc,hz,hf,w,hw⟩ := weights d hs h₀ hn
  obtain ⟨S,hS⟩ := d.toFace.clock
  rw [hf] at hS
  exact clash hS hc hz hw

end J2.ThreeEightyNine
