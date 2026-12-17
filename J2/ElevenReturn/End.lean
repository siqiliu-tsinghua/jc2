module

public import J2.ElevenReturn.Bottom

/-! # The two weight-nine equations rule out the elevenfold orbit -/

@[expose] public section
noncomputable section
namespace J2.ElevenReturn
open TwinTwelve Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} {a b J : K} {f : Polynomial K}

theorem exclude (h : Frame P Q f a b J) (hg : TwinTwelve.Later (center a P) (center a Q) 25 11 8 30 1) :
    False := by
  obtain ⟨F,G,t,u,d,N,hs⟩ := h.orbit_table .eleven hg
  obtain ⟨U,V,J,L,R,x,y,z,he⟩ := hs.scaled (by decide)
  exact (prepare he).impossible

end J2.ElevenReturn
