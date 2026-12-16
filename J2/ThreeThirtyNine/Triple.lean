module

public import J2.ThreeThirtyNine.Table
public import J2.ThreeThirtyNine.Eight
public import J2.TwoEightyEight.Triple

/-! # Combined pole budget for the conjugate triple roots and the eightfold branch -/

@[expose] public section
noncomputable section
namespace J2.ThreeThirtyNine
open Polynomial Residue Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}

private theorem combined {m : ℕ} (g : Centered P Q 2 3 96 16 m) (hm : m = 40 ∨ m = 56) :
    False := by
  have hs : rowSites (afterNine 336 339) 2 3 96 16 m =
      [(⟨40,16,8,3,8,5,3⟩, ⟨40,8,[]⟩),(⟨56,16,4,1,8,3,8⟩,⟨56,8,[]⟩)] := by
    rw [to339]; rcases hm with rfl|rfl <;> decide +kernel
  obtain ⟨T,h⟩ := g.toNormal.horizontal_data
  apply h.uniform_poles (by decide : 6*16 ≤ 96) (by decide : 21+96 < 21*6)
  intro t ht R W hp hr hd
  obtain ⟨H,z,M,B,u,v,D,c,k,path,q,he,hm⟩ :=
    h.row_site g (by omega) ht (lo := 336) (hi := 339) (by decide) (by decide)
  rw [hs,List.mem_cons,List.mem_singleton] at hm
  rcases hm with hm|hm <;> rw [Prod.mk.injEq,Sieve.Edge.mk.injEq] at hm <;>
    rcases hm with ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  case inr =>
    rw [← he]
    exact eight_pole q.toBranch hp hr hd
  obtain ⟨hn,hx⟩ := TwoEightyEight.triple_pole q.toBranch hp hr hd
  rw [← he]
  change slice R 31 ≠ 0 ∧ 21*(W*slice _ 32).rootMultiplicity 0 ≤
    21*((slice R 31).rootMultiplicity 0+1)+40
  exact ⟨hn,by omega⟩

theorem orbit (g : Routed P Q H z 2 3 96 16 40 16 8 3 8 5 3 ⟨40,8,[]⟩) : False := by
  exact combined g.centered (.inl rfl)

theorem eight (g : Routed P Q H z 2 3 96 16 56 16 4 1 8 3 8 ⟨56,8,[]⟩) : False := by
  exact combined g.centered (.inr rfl)

end J2.ThreeThirtyNine
