module

public import J2.TwoTwentyFive.Twelve
public import J2.Path.SingleOrbit
public import J2.Cover.Full

/-! # Exclusion of the twelvefold column at (150,225) -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFive
open Polynomial Poles Residue

open TwoTen.Nine (square square_bound)
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R : Plane K}
    {f : Polynomial K} {J z : K}

namespace Zero
variable (h : Data 2 3 15 4 15 6 P Q R f J) (hn : z ≠ 0) (hz : f.rootMultiplicity z = 12)
    (h₀ : f.rootMultiplicity 0 = 3) (hl : ∀ t, t ≠ z → f.rootMultiplicity t ≤ 3)
include h hn hz h₀ hl

theorem moments : entry R 16 29 ≠ 0 ∧
    ((∀ a, Value (center z P) (linear a*center z Q) 24 320 19 0) → False) := by
  obtain ⟨G,hG,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hG
  apply twelve (h.chart hz (by decide))
    (Cluster.parent_of_order (by decide) h.monic.ne_zero h.first (dvd_of_eq h₀) z)
    (centered_top h.first hG) (centered_top h.second hG)
  exact h.isolate_below hz hn (by decide) (by omega) hl (by decide)
    (by intro j hj hh; constructor <;> omega)

theorem diagonal (hp : Level (dir 1 1) P 30) (hq : Level (dir 1 1) Q 45) : False := by
  apply (moments h hn hz h₀ hl).2
  intro a
  obtain ⟨W,hw,he⟩ := Data.diagonal_test h.table.monic (by decide) hp hq
    (square_bound z a) (N := 320) (i := 19) (by decide)
  have hv := h.isolate_multiple hw hz hn (by decide) (by omega) hl
    (by decide : 19+2*(2*15) < 320) (by intro j hj hh; constructor <;> omega)
  have ha : center z (square z a) = linear a := by simp [center,square,linear]
  rwa [map_mul,ha,he] at hv

end Zero

theorem tenth (h : Branch P Q R z 75 2 3 60 15 5 1 15 4 12) : False := by
  obtain ⟨_,_,_,_,g,_,_⟩ := Cover.full h (γ := 6) rfl rfl
  obtain ⟨hz,hl⟩ := h.single_orbit (l := 3) (by decide) (by decide +kernel)
  obtain ⟨L,κ,ho,hz'⟩ := h.positions
  have hc := h.corners ho hz'
  rw [show (Sieve.Edge.mk 60 15 5 1 15 4 12).corners 2 3 =
    [(0,[12])] by decide +kernel,List.mem_singleton,Prod.mk.injEq] at hc
  have h₀ : (GD.unitLeading (col R)).rootMultiplicity 0 = 3 := by
    rw [(h.column_positions ho).order_zero,← Opposite.masses_total,hc.2]
    rfl
  have hn := pow_ne_zero 5 h.root_ne
  have hv := (Zero.moments g hn hz h₀ hl).1
  obtain ⟨_,_,_,g',hp,hq⟩ := g.equality_cap (by decide) (by decide) (z := z^5)
    (by omega) (by omega) (i := 16) rfl hv
  exact Zero.diagonal g' hn hz h₀ hl hp hq

end J2.TwoTwentyFive
