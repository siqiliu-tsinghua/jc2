module

public import J2.TwoFiftyTwo.Table
public import J2.Eightfold.Direct
public import J2.Path.UniqueCenter

/-! # Two heavy centres of mass 33 at height twelve -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo
open Sieve Eightfold

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

private theorem sites12 :
    (sites (remaining 252 254) 2 3 72 12).all (fun t =>
      decide (t.2.endpoint ≤ 39 → t.1 = Edge.mk 33 12 3 1 3 2 8 ∧ t.2.endpoint = 33)) = true := by
  rw [to254]
  decide +kernel

theorem tenth (g : Routed P Q H z 2 3 72 12 33 12 3 1 3 2 8 ⟨33,3,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  have ho : (row T).rootMultiplicity 0 = 33 := h.order_zero g.centered
  apply marked_places h (by decide : 16+72 < 16*(72/12))
  intro t ht
  obtain ⟨L,a,M,B,u,v,D,c,k,path,hg,he,hm⟩ := h.site ht (lo := 252) (hi := 254)
    (by decide) (by decide)
  have hl : path.endpoint ≤ 39 := by
    by_cases hn : t = 0
    · rw [he,hn,ho]; decide
    have hh := Cover.two_orders h.ne hn
    rw [ho,h.degree] at hh
    omega
  obtain ⟨h₁,h₂⟩ := of_decide_eq_true (List.all_eq_true.mp sites12 _ hm) hl
  change path.endpoint = 33 at h₂
  simp only [Edge.mk.injEq] at h₁
  rcases h₁ with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨by omega,_,L,a,hg.toBranch,mark hg.toBranch (by decide) (by decide)
    (by decide +kernel)⟩

end J2.TwoFiftyTwo
