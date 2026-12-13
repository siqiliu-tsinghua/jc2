module

public import J2.TwoTen.Ten.Death
public import J2.TwoTen.Ten.Missing

/-! # Exclusion of the tenfold root for (126,210) -/

@[expose] public section
namespace J2.TwoTen.Ten
open Check Check.Packed

variable {K : Type*} [Field K] {P Q H : Plane K} {J e δ c a m z : K}

def clearedSlots (s : ℕ) :=
  (List.range 5).all fun i => (List.range 11).all fun j =>
    Packed.cleared Layers.tails (grid s (i+1) j).1

theorem entries {s : ℕ} {σ : ℕ → K} (hp : Represents σ (grid s) P)
    (h : Knows σ Layers.key Layers.tails) (he : clearedSlots s = true)
    (i : Fin 5) (j : Fin 11) : entry P (i.val+1) j.val = 0 := by
  have h₁ := List.all_eq_true.mp he i.val (List.mem_range.mpr i.isLt)
  have h₂ := List.all_eq_true.mp h₁ j.val (List.mem_range.mpr j.isLt)
  rw [← hp,h.cleared h₂,mul_zero]

theorem Reduced.impossible [CharP K 37] (g : Reduced P Q J e δ c a m)
    (ha : value (inputs P Q J e δ c a m) (code 3 0 5) = 1) : False := by
  have ht := Layers.all_rows g.corner ha g.last g.solution
  obtain ⟨i,hi⟩ := g.live
  apply hi
  rcases i with i|⟨(_|_),i,j⟩
  · fin_cases i
    · exact (read_scaleCode P Q J e δ c a m).symm.trans (ht.cleared (by decide +kernel))
    · exact (read_delta P Q J e δ c a m).symm.trans (ht.cleared (by decide +kernel))
    · exact (read_gamma P Q J e δ c a m).symm.trans (ht.cleared (by decide +kernel))
    · exact (read_alpha P Q J e δ c a m).symm.trans (ht.cleared (by decide +kernel))
    · exact (read_beta P Q J e δ c a m).symm.trans (ht.cleared (by decide +kernel))
  · exact entries g.grids.1 ht (by decide +kernel) i j
  · exact entries g.grids.2 ht (by decide +kernel) i j

theorem Reduced.absurd [CharP K 37] (g : Reduced P Q J e δ c a m) : False := by
  obtain ⟨U,V,κ,d,l,t,r,h,ha⟩ := g.normal (Corner.first_ne g.corner g.last)
  exact h.impossible ha

theorem exclude [CharZero K] [IsAlgClosed K]
    (h : Branch P Q H z 42 3 5 30 12 3 1 6 2 10) : False := by
  obtain ⟨U,V,W,x,J,hx,g⟩ := input h
  obtain ⟨A,hA,_,_,_,_,_,_,_,_,r⟩ := reduce g hx
  exact r.absurd

end J2.TwoTen.Ten
