module

public import J2.SevenReturn.Flat
public import J2.SevenReturn.Cubic

/-! # The sevenfold orbit gives an impossible quartic -/

@[expose] public section
noncomputable section
namespace J2.SevenReturn
open TwinTwelve Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} {a b J : K} {f : Polynomial K}

theorem exclude (h : Frame P Q f a b J) (hg : TwinTwelve.Later (center a P) (center a Q) 15 7 16 20 5) :
    False := by
  obtain ⟨F,G,t,u,d,N,hs⟩ := h.orbit_table .seven hg
  obtain ⟨P,Q,J,L,N,x,y,z,he⟩ := hs.scaled (by decide)
  obtain ⟨V,R,U,hq⟩ := quartic he
  let σ := assignment V R U J L N x y z
  have hd := hq.data
  by_cases ht : Check.value σ (tag 2 0 3) = 0
  · exact Flat.impossible ⟨hd,ht⟩
  exact Cubic.impossible ⟨hd,ht⟩

end J2.SevenReturn
