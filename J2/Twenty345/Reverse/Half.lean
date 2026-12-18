module

public import J2.Twenty345.Reverse.Window

/-! # The split has a root of multiplicity twenty in each of the two windows -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Reverse
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Poles Minors Residue
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f A : K[X]} {T : ℕ → Plane K}
    {s : Finset K} {m : K → ℕ} {u c : K}
    {w : Weight} {z : K} {r l a d n : ℕ}

namespace Window
variable (g : Window P Q R f J l)
include g

theorem root :
    ∃ z : K, z ≠ 0 ∧ (faceCol (dir 2 l) (40*(l:ℤ)) P).rootMultiplicity z = 20 := by
  have hp := g.level
  have hl := g.width
  have hx : 0 < dir 2 l 0 := by simp
  have hy : 0 < dir 2 l 1 := by simp;omega
  have ht := top_of_mem hp (vertex g.toInput) (by simp [wt_idx])
  have hd := hp.faceCol_degree (vertex g.toInput) hx hy
  have hn := ht.faceCol_ne hx.ne'
  have hg : Gaps 2 (faceCol (dir 2 l) (↑(40:ℕ)*dir 2 l 1) P) :=
    nonintegral_gap (by simp; omega)
  have hz : (faceCol (dir 2 l) (↑(40:ℕ)*dir 2 l 1) P).rootMultiplicity 0 < 40 := by
    apply lt_of_le_of_ne ((order_le_degree _ _).trans_eq hd)
    intro he
    have hc : PureCorner (dir 2 l) P 0 40 0 := by
      simpa [PureCorner,wt_idx] using full_multiplicity hn hd he
    apply g.split
    simpa [MonoRow,MonoCorner,wt_idx] using pure_corner_zero hx.ne' hc
  obtain ⟨z,hz,hk,he⟩ := hg.order_at_zero hn (hz.trans_eq hd.symm)
  have hb := orders g.toInput hx (by simp;omega) (by simp;omega) hp z
  simp only [Nat.cast_ofNat,dir_one] at hk he hb hd
  exact ⟨z,hz,by omega⟩

theorem pole : ∃ z : K,
    (border (reindex (dir 2 l) (40*(l:ℤ)) 1 P)).rootMultiplicity z = 20 := by
  obtain ⟨z,_,hz⟩ := g.root
  have hp : Bound (dir 2 l) P (40*(l:ℤ)) := g.level
  exact ⟨z,by rw [hp.border_reindex];exact hz⟩

end Window

end J2.Twenty345.Reverse
