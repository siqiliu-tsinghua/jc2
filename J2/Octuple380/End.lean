module

public import J2.Octuple380.Classify

/-! # The octuple orbit in the first path at degree 380 -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Polynomial IntegralAxis

variable {K : Type*} [Field K] {a b c d u v w k t J : K}
    {A B D H I L V W M N Z U S E R P Q f g T : K[X]} {i j n m : ℕ}

variable [CharZero K] [IsAlgClosed K]

theorem System.exclude (h : System A D B I W H J a b) : False := by
  obtain ⟨_,_,_,_,_,hf,hg,df,dg,hk,he,hc⟩ := h.obstruction
  obtain ⟨O,hO⟩ := Good.over_prime K (by decide : Nat.Prime 7)
  let _ := Good.closed_residue O
  obtain ⟨_,_,_,_,hs⟩ := to_seven O hf hg df dg hk he hc
  exact hs.exclude

theorem exclude {P Q H : Plane K} {z : K} (h : Input P Q H z) : False := by
  obtain ⟨_,_,_,_,_,hm⟩ := model h
  exact (system hm).exclude

end J2.Octuple380
