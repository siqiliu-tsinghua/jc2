module

public import J2.ThreeNineteen.Table
public import J2.ThreeNineteen.Sites
public import J2.TwoFiftyTwo.Seventeen.Input
public import J2.Eightfold.Direct
public import J2.Residue.Ceiling

/-! # Two marked sites of mass 42 and two groups of six direct paths -/

@[expose] public section
noncomputable section
namespace J2.ThreeNineteen
open Polynomial Residue Eightfold Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}

/-- Two available sites of order 42 share the same pole estimate. -/
theorem pair (g : Routed P Q H z 2 3 90 15 42 15 3 1 3 2 8 ⟨42,3,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  have ho : (row T).rootMultiplicity 0 = 42 := h.order_zero g.centered
  apply marked_places h (by decide : 21+90 < 21*(90/15))
  intro t ht
  obtain ⟨L,a,M,B,u,v,D,c,k,path,hg,he,hm⟩ := h.screened ht (lo := 315) (hi := 319)
    (by decide) (by decide)
  have hl : path.endpoint ≤ 48 := by
    by_cases hn : t = 0
    · rw [he,hn,ho]; decide
    have hh := Cover.two_orders h.ne hn
    rw [ho,h.degree] at hh
    omega
  have hs : (sites (afterNine 315 319) 2 3 90 15).all (fun t =>
      decide (t.2.endpoint ≤ 48 → t.1 = Edge.mk 42 15 3 1 3 2 8 ∧ t.2.endpoint = 42)) = true := by
    rw [to319]
    decide +kernel
  obtain ⟨h₁,h₂⟩ := of_decide_eq_true (List.all_eq_true.mp hs _ hm) hl
  change path.endpoint = 42 at h₂
  simp only [Edge.mk.injEq] at h₁
  rcases h₁ with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨by omega,_,L,a,hg.toBranch,mark hg.toBranch (by decide) (by decide)
    (by decide +kernel)⟩

theorem seventeen (g : Routed P Q H z 2 3 84 21 57 21 3 1 6 2 17 ⟨57,3,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  have hc := h.no_second g.centered (lo := 315) (hi := 319)
    (by decide) (by decide) (by rw [to319]; decide +kernel)
  have hp := h.minimal.horizontal h.left
  have hq := h.minimal.horizontal_right h.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (by decide) hq.bound
  have ha := pow_ne_zero n h.top_orders.1
  obtain ⟨hn,hord⟩ := TwoFiftyTwo.marked_order g.toBranch (by decide)
    (by unfold TwoFiftyTwo.seventeenCorners; decide +kernel)
    hp hr (mul_ne_zero ha h.top_orders.1)
  exact h.single_strict hc hr ha hn hord (by decide) (by decide)

theorem eight (g : Routed P Q H z 2 3 84 21 60 21 3 1 3 2 8 ⟨60,3,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  have hc := h.no_second g.centered (lo := 315) (hi := 319)
    (by decide) (by decide) (by rw [to319]; decide +kernel)
  have hp := h.minimal.horizontal h.left
  have hq := h.minimal.horizontal_right h.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (by decide) hq.bound
  have ha := pow_ne_zero n h.top_orders.1
  obtain ⟨hn,hord⟩ := direct g.toBranch
    (mark g.toBranch (by decide) (by decide) (by decide +kernel))
    hp hr (mul_ne_zero ha h.top_orders.1)
  exact h.single_strict hc hr ha hn hord (by decide) (by decide)

end J2.ThreeNineteen
