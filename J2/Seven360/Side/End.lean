module

public import J2.Seven360.Side.Cap
public import J2.Seven360.Pattern

/-! # The ramified side over the lone sevenfold centre -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

open Side CommonRow Cluster

theorem track40 (g : Side.Route P Q H z) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,F,p,ho,hl⟩ := hp.head.orbits
  have hh : 24 = 12+3*l := p.rise
  obtain rfl : l = 4 := by omega
  change ParentFace P Q L at p
  obtain ⟨a,b,J,ha,hb,t⟩ := p.coordinates
  have hz : (GD.unitLeading (col L)).rootMultiplicity 0 = 12 := by
    rw [GD.unit_order p.col_ne,p.col_zero]
  have hi := index102 g p ha hb t hz
  have hq : Quiet (outer P 48 a) (outer Q 72 b) 12 35 := quiet t hi hz ho hl
  obtain ⟨u,v,J',hu,hv,hf⟩ := Cover.face_coordinates g.toBranch
  obtain ⟨hp',h₁⟩ := gap (a := 1) p.first.bound g.leading_left.bound rfl rfl a (B := 12)
  obtain ⟨hq',h₂⟩ := gap (a := 1) p.second.bound g.leading_right.bound rfl rfl b (B := 12)
  have h : Passage (outer P 48 a) (outer Q 72 b)
      (MvPolynomial.C u*columnAt 4 8 P) (MvPolynomial.C v*columnAt 4 12 Q)
      12 3 35 (u/a) (v/b) := by
    refine ⟨hp',hq',?_,?_,hq,div_ne_zero hu ha,div_ne_zero hv hb,
      by decide,by decide,by decide⟩
    · change MvPolynomial.C (u/a)*focus 1 1 (2*12) (MvPolynomial.C a*reindex
        (mixed ↑(13:ℕ) ↑(3:ℕ)) (↑(2*24:ℕ)) 1 P) = _
      rw [h₁,map_mul,ramify_C,← mul_assoc,← map_mul,div_mul_cancel₀ _ ha,map_mul,ramify_C]
    change MvPolynomial.C (v/b)*focus 1 1 (3*12) (MvPolynomial.C b*reindex
      (mixed ↑(13:ℕ) ↑(3:ℕ)) (↑(3*24:ℕ)) 1 Q) = _
    rw [h₂,map_mul,ramify_C,← mul_assoc,← map_mul,div_mul_cancel₀ _ hb,map_mul,ramify_C]
  obtain ⟨M,w,hw⟩ := (pattern g.toBranch (by omega) rfl).collect hf (by decide)
  have he : group (GD.unitLeading (col H)) 7 = {z^4} := by
    ext t
    rw [Finset.mem_singleton]
    refine ⟨fun ht => ?_,fun h => h.symm ▸ hw⟩
    by_contra hn
    have hh' := Cover.two_orders hf.monic.ne_zero hn
    rw [w.order t ht,w.order _ hw,hf.degree] at hh'
    omega
  rw [he] at w
  exact above p g.centered (k := 4) rfl (by decide) ha hb t (h := 2) (by decide)
    (d := 1) (by decide) (l := 55) (by decide) (n := 400) (fun u => second w h u)

end J2.Seven360
