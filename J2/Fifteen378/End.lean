module

public import J2.Fifteen378.Cubic
public import J2.Fifteen378.Integral

/-! # Exclusion of the fifteenfold route at degree 378

After the exterior reduction the residues of Q and yQ both vanish at
the target indices. At width 2 this rules out the quintuple positions.
At width 8/3 the first moment descends through the cubic orbits. The
clock determines their quintic, and the squared residues satisfy an
explicit equation incompatible with zero sum in characteristic zero.
-/

@[expose] public section
noncomputable section
namespace J2.Fifteen378
open Polynomial Residue Poles Cluster

theorem exclude {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}
    (g : Routed P Q H z 2 3 105 21 105 21 7 1 42 6 15 ⟨105,7,[]⟩) : False := by
  obtain ⟨A,B,f,J,h,hp⟩ := start g.toBranch
  obtain ⟨U,V,h',hu⟩ := h.lower (by decide) hp
  obtain ⟨a,b,H,L,i,j,d,e,s⟩ := h'.resolve
  have ht := h'.shifted a b
  obtain ⟨hv,hw⟩ := ht.moments (level_shifted hu a b)
  rcases s.picked with ⟨hi,hj,hd,he,hex,h₀,hl⟩|⟨hi,hj,hd,he,h₀,hl⟩
  · dsimp only at hi hj hd he
    subst i j d e
    exact width_two ht s hex h₀ hl hv hw
  dsimp only at hi hj hd he
  subst i j d e
  exact width_cubic ht s h₀ hl hv

end J2.Fifteen378
