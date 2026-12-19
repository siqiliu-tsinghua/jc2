module

public import J2.FourOhFour.Table
public import J2.Path.Survivor

/-! # No minimal counterexample of degree 401 through 404 -/

@[expose] public section
namespace J2

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}

theorem MinBad.le_four_hundred (h : MinBad P Q) (hd : Q.totalDegree ≤ 404) :
    Q.totalDegree ≤ 400 := by
  by_contra! hl
  obtain ⟨t,ht,_⟩ := h.survivor (show 401 ≤ Q.totalDegree by omega) hd
  rw [Sieve.to404] at ht
  exact List.not_mem_nil ht

theorem jc2_404_of_400 (h : JC₂ 400 K) : JC₂ 404 K :=
  jc2_of_no_minBad fun P Q g hd =>
    g.bad (h P Q (max_le (g.ordered.trans (g.le_four_hundred hd))
      (g.le_four_hundred hd)) g.keller)

end J2
