module

public import J2.Eight378.Center
public import J2.TwoFiftyTwo.Seventeen.Input

/-! # The horizontal estimate at height 21 and the full column at height 33 -/

@[expose] public section
noncomputable section
namespace J2.Seventeen378
open Polynomial Poles Residue
open scoped Classical

open Sieve Seventeen
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H T L G R : Plane K} {z v : K} {i : ℕ}

theorem track13 (g : Routed P Q H z 2 3 105 21 57 21 3 1 6 2 17 ⟨57,3,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  have hc := Eight378.center h (h.order_zero g.centered)
    (by decide) (by decide) (by rw [to379]; decide +kernel)
  have hp := h.minimal.horizontal h.left
  have hq := h.minimal.horizontal_right h.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (by decide) hq.bound
  have ha := pow_ne_zero n h.top_orders.1
  obtain ⟨hn,hord⟩ := TwoFiftyTwo.marked_order g.toBranch (by decide)
    (by unfold TwoFiftyTwo.seventeenCorners; decide +kernel)
    hp hr (mul_ne_zero ha h.top_orders.1)
  exact h.single_strict hc hr ha hn hord (by decide) (by decide)

theorem column (h : Branch P Q G z 126 2 3 93 33 3 1 6 2 17) :
    ∃ (U V W : Plane K) (F : K[X]) (J : K), Column 33 4 U V W F J := by
  obtain ⟨U,V,W,L,g,_,_⟩ := Cover.full h (γ := 4) rfl rfl
  have hm := TwoFiftyTwo.seventeen_mark h (by decide)
    (by unfold TwoFiftyTwo.seventeenCorners; decide +kernel) g.toFace
  exact ⟨_,_,_,_,_,g.translate (z^3),hm.root,hm.light,hm.multiple⟩

end J2.Seventeen378
