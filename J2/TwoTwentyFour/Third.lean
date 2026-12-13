module

public import J2.TwoTwentyFour.Half
public import J2.TwoTwentyFour.Second

/-! # The two tests at the sixfold point of (64,224) -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFour
open Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H R : Plane K} {f : Polynomial K} {z J : K}

theorem Third.diagonal (h : Six 2 P Q R f J z) (hn : z ≠ 0)
    (hp : Level (dir 1 1) P 16) (hq : Level (dir 1 1) Q 56) : False := by
  apply (reduction h.at_six h.parent).2
  intro a
  have h₂ : Level (dir 1 1) (P^2) (2*16) := by
    unfold Level
    rw [Nat.cast_mul,mul_assoc]
    exact hp.pow 2
  obtain ⟨W,hw,he⟩ := Data.diagonal_test (h.table.monic.pow 2) (by decide) h₂ hq
    (Second.linear_bound z a) (N := 320) (i := 27) (by decide)
  have hb : border (P^2) = f^4 := by rw [map_pow,h.first,← pow_mul]
  have h₀ : f.IsRoot 0 := (Polynomial.rootMultiplicity_pos h.monic.ne_zero).mp
    (Nat.pos_of_dvd_of_pos h.index (by decide))
  have hv := hw.rational_isolate (r := 4) (m := 8) (i := 27) hb h.monic h.degree
    h₀ (by decide) hn h.root (by decide) (by decide)
    ((h.source.multiple (Second.linear z a)).denominator (by decide : 0 < 2)) (by
      intro t ht _
      have := h.light t ht
      constructor <;> omega)
  have ha : center z (Second.linear z a) = weight a := by simp [center,Second.linear,weight]
  rwa [map_pow,map_mul,ha,he] at hv

theorem third (h : Branch P Q H z 32 2 7 24 8 4 1 8 3 6) : False := by
  obtain ⟨U,V,R,f,J,g⟩ := six h (by decide)
  have hv := g.select (i := 41) (N := 320) (by decide) (by intro j hj; omega)
  have hs : entry R 41 15 ≠ 0 := fun he => (Third.reduction g.at_six g.parent).1 (he ▸ hv)
  have hz := g.root
  obtain ⟨_,_,_,g',hp,hq⟩ := g.equality_cap (by decide) (by decide)
    (z := z^4) (by omega) (by omega) (i := 41) rfl hs
  exact Third.diagonal ⟨g',hz,g.light,g.index⟩ (pow_ne_zero _ h.root_ne) hp hq

end J2.TwoTwentyFour
