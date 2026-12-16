module

public import J2.NineTwelve.Fifth
public import J2.Cover.Masses

/-! # A single heavy twelve cannot supply the vanishing horizontal entry -/

@[expose] public section
noncomputable section
namespace J2.NineTwelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K]
    {P Q H R U V T W G A B D E : Plane K} {J u v w p q z a b l c : K}
    {f g L M : K[X]} {m n i j k N : ℕ}

variable {d e r s t : K}



variable [CharZero K] [IsAlgClosed K]

theorem isolated (h : Face 2 3 12 3 24 P Q f J) (hr : AtIndex P Q 48 180 13 0)
    (hz : f.rootMultiplicity z = 12) (h₃ : f.rootMultiplicity t = 3)
    (hl : ∀ x : K, x ≠ z → f.rootMultiplicity x ≤ 4) : False := by
  obtain ⟨i,hi⟩ := CommonRow.index h (z := z) (by rw [hz]; decide) (by rw [hz]; decide)
  obtain ⟨B,R,hw,he⟩ := hr
  have hb := hw.border_of_degree (by decide) (h.monic.pow 2) (by rw [natDegree_pow,h.degree])
    one_ne_zero (by rw [map_one,one_mul,h.first])
  have hv := hw.select (z := z) (k := 24) (i := 13)
    (by rw [hb,order_pow h.monic.ne_zero,hz]) (by decide) (by decide) (by decide)
    h.source (by
      intro x hx _
      have := hl x hx
      rw [hb,order_pow h.monic.ne_zero]
      constructor <;> omega)
  rw [he] at hv
  obtain ⟨d,_,hd⟩ := power h hz h₃ hi hv
  simp [h.jn] at hd

theorem single (h : Face 2 3 12 3 24 P Q f J) (hr : AtIndex P Q 48 180 13 0)
    (ho : Orbits f L 1 m) (hl : Opposite.masses L = [12,3,3,3]) : False := by
  obtain ⟨b,_,hb⟩ := (Opposite.masses_mem L).mp (show 12 ∈ Opposite.masses L by simp [hl])
  have hn : b ≠ 0 := by
    intro he
    rw [he,rootMultiplicity_eq_zero ho.nz] at hb
    omega
  have hd := ho.total
  rw [h.degree,← Opposite.masses_total L,hl] at hd
  have hm : f.rootMultiplicity 0 = 3 := by rw [ho.order_zero]; simp at hd; omega
  apply isolated h hr (z := b) (by rw [ho.order hn,pow_one,hb]) hm
  intro p hp
  by_cases hz : p = 0
  · rw [hz,hm]; decide
  obtain ⟨xs,_,hs,_,ht⟩ := Cover.large ho 4
  have hx : xs.length = 1 := by rw [hs,hl]; rfl
  obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp hx
  by_cases he : b = u
  · subst u
    exact ht p hz (by simp [hp])
  have := ht b hn (by simp [he])
  rw [ho.order hn,pow_one,hb] at this
  omega

end J2.NineTwelve
