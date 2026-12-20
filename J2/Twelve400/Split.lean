module

public import J2.Twelve400.Long

/-! # Three smaller splits left at the twelvefold centre -/

@[expose] public section
noncomputable section
namespace J2.Twelve400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD

variable [CharZero K] [IsAlgClosed K]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem choices : live 3 4 20 4 12 0 1 12 =
    [⟨1,2,28,7,0,[6]⟩,⟨3,2,4,5,0,[2,2,2]⟩,⟨3,2,4,5,0,[6]⟩,
     ⟨13,8,4,19,4,[1]⟩,⟨18,11,4,26,1,[1]⟩] := by
  decide +kernel

structure Scene (P Q R H : Plane K) (f l : K[X]) (J : K) (m d e : ℕ)
    (orders : List ℕ) : Prop where
  data : Data 3 4 20 4 20 6 P Q R f J
  atOrigin : f.rootMultiplicity 0 = 12
  light : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 4
  chart : Chart P Q 3 4 20 4 12
  tie : Tie P Q 3 4 12 m 2
  cut : Cut 3 4 20 4 12 m 2 d e
  split : Split P Q H 3 4 12 m 2
  orbits : Orbits (unitLeading (col H)) l 2 0
  masses : Opposite.masses l = orders

theorem reduce (h : Data 3 4 20 4 20 6 P Q R f J)
    (hz : f.rootMultiplicity 0 = 12) (hl : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 4) :
    ∃ U V S H : Plane K, ∃ l : K[X],
      Scene U V S H f l J 1 28 7 [6] ∨ Scene U V S H f l J 3 4 5 [2,2,2] ∨
      Scene U V S H f l J 3 4 5 [6] := by
  have g := h.at_zero hz (by decide)
  obtain ⟨U,V,a,b,d,e,path,q,t,u,ht|⟨hlt,H,w,hm⟩⟩ := g.resolve
  · exact absurd (q.gridEnd t u ht (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split q (transfer g.parent_index path.border_eq.1)
    (grid_one _) (grid_one _) t u hlt w hm
  obtain ⟨S,hs⟩ := Fourteen400.shifted h path
  rw [choices] at hL
  simp only [List.mem_cons,List.not_mem_nil,or_false,Choice.mk.injEq] at hL
  rcases hL with hL|hL|hL|hL|hL <;>
    obtain ⟨rfl,rfl,rfl,rfl,hz',hl'⟩ := hL <;> rw [hz'] at ho
  · exact ⟨_,_,_,_,_,.inl ⟨hs,hz,hl,q,t,u,w,ho,hl'⟩⟩
  · exact ⟨_,_,_,_,_,.inr (.inl ⟨hs,hz,hl,q,t,u,w,ho,hl'⟩)⟩
  · exact ⟨_,_,_,_,_,.inr (.inr ⟨hs,hz,hl,q,t,u,w,ho,hl'⟩)⟩
  · exact (eight hs hz hl q t u w ho hl').elim
  · exact (eleven hs hz hl q t u w ho hl').elim

end J2.Twelve400
