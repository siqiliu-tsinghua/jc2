module

public import J2.TwoFiftyFive.Triple.Column
public import J2.TwoFiftyFive.Triple.Exclude

/-! # Eliminating both fifteen-degree columns via the clock at eleven -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K} {k : ℕ} {f : Polynomial K}

theorem TripleColumn.impossible (h : TripleColumn f) : False := by
  obtain ⟨A,hA⟩ := Good.over_prime K (by decide : Nat.Prime 11)
  obtain ⟨s,m,x,u,a,b,c,hd,hg,hp,hb⟩ := Triple.normalized h A
  exact Triple.impossible hd hg hp hb

theorem fifteen_end (g : Branch P Q H z 85 2 3 70 15 5 1 5 4 k)
    (hk : k = 2 ∨ k = 3) : False :=
  (fifteen_column g hk).impossible

theorem fourth (g : Branch P Q H z 85 2 3 70 15 5 1 5 4 2) : False :=
  fifteen_end g (.inl rfl)

theorem fifth (g : Branch P Q H z 85 2 3 70 15 5 1 5 4 3) : False :=
  fifteen_end g (.inr rfl)

end J2.TwoFiftyFive
