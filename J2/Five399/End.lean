module

public import J2.Five399.Exclude
public import J2.ThreeNinetyNine.Table
public import J2.Cover.Full
public import J2.Path.SingleOrbit

/-! # The last track with larger degree 399 -/

@[expose] public section
noncomputable section
namespace J2.Five399
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD
open scoped Classical

variable {w t e x₁ x₂ r s : K}

variable [CharZero K] [IsAlgClosed K]

theorem branch (h : Branch P Q H z 133 2 3 84 49 7 4 7 3 5) : False := by
  obtain ⟨_,_,_,_,g,hp,hq⟩ := Cover.full h (γ := 11) rfl rfl
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have ht := h.column_positions ho
  have hc := h.corners ho hz
  rw [show (Sieve.Edge.mk 84 49 7 4 7 3 5).corners 2 3 =
    [(0,[5,2,2,2,1]),(0,[5,5,1,1]),(0,[5,5,2])] by decide +kernel] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hc
  have hd : L.natDegree = 12 := by
    rw [← Opposite.masses_total]
    rcases hc with h|h|h <;> rw [h.2] <;> rfl
  rw [hd,show 49-4*12 = 1 by decide] at ht
  refine impossible g ?_ ht hz hp hq
  intro w
  by_cases hw : w = 0
  · rw [hw,ht.order_zero]
    decide
  rw [ht.order hw]
  by_contra! hn
  have hm := (Opposite.masses_mem L).mpr ⟨w^4,(GD.root_mem ht.ne).mpr (by omega),rfl⟩
  rcases hc with h|h|h <;> simp [h.2] at hm <;> omega

end J2.Five399

namespace J2.ThreeNinetyNine

theorem track5 {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}
    (h : Routed P Q H z 2 3 84 49 84 49 7 4 7 3 5 ⟨84,7,[]⟩) : False :=
  Five399.branch h.toBranch

end J2.ThreeNinetyNine
