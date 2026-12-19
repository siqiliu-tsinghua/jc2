module

public import J2.Seven360.Fourth.Single
public import J2.Seven360.Double.Translation

/-! # The two charts at the outer and inner roots -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Fourth

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}

variable {α β u v c e : K}


open Cluster CommonRow
structure Exterior (P Q : Plane K) : Prop where
  monic : MonicY P 48
  first : Bound (dir 1 6) P 288
  second : Bound (dir 1 6) Q 432
  pair : ∃ f J, Face 2 3 24 4 24 P Q f J

structure InnerMap (P Q U V : Plane K) (α β : K) : Prop where
  left : Bound (inward 1 1) P (-40)
  first : MvPolynomial.C α*zoom 1 1 P = x K^40*U
  second : MvPolynomial.C β*zoom 1 1 Q = x K^60*V
  unit : α ≠ 0
  unit' : β ≠ 0

omit [CharZero K] [IsAlgClosed K] in
theorem innerMap (t : Side.Passage P Q U V 20 1 29 α β) : InnerMap P Q U V α β := by
  have hl := t.left
  have hr := t.right
  have h₁ := t.first
  have h₂ := t.second
  simp only [ramify,zoom,pow_zero,pow_one,one_mul,subst_id] at h₁ h₂
  refine ⟨hl,?_,?_,t.unit,t.unit'⟩
  · rw [zoom_eq hl,← h₁,mul_left_comm]
    rfl
  rw [zoom_eq hr,← h₂,mul_left_comm]
  rfl

set_option maxHeartbeats 700000 in
theorem paired (g : Route P Q H z) :
    ∃ P Q U V A f M J α β v w, Exterior P Q ∧ Satellite P Q A ∧
      InnerMap P Q U V α β ∧ v ≠ w ∧ Sites (K := K) 20 U V f J {v,w} M := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,F,p,ho,hl⟩ := hp.head.orbits
  have hh : 24 = 20+1*l := p.rise
  obtain rfl : l = 4 := by omega
  change ParentFace P Q L at p
  obtain ⟨a,b,J,ha,hb,t⟩ := p.coordinates
  have hz : (GD.unitLeading (col L)).rootMultiplicity 0 = 20 := by
    rw [GD.unit_order p.col_ne,p.col_zero]
  have hi := index102 g p ha hb t hz
  obtain ⟨A,hA⟩ := satellite t hi hz ho hl
  obtain ⟨u,v,J',hu,hv,hf⟩ := Cover.face_coordinates g.toBranch
  obtain ⟨hp',h₁⟩ := gap (a := 1) p.first.bound g.leading_left.bound rfl rfl a (B := 20)
  obtain ⟨hq',h₂⟩ := gap (a := 1) p.second.bound g.leading_right.bound rfl rfl b (B := 20)
  have h : Side.Passage (outer P 48 a) (outer Q 72 b)
      (MvPolynomial.C u*columnAt 4 8 P) (MvPolynomial.C v*columnAt 4 12 Q)
      20 1 29 (u/a) (v/b) := by
    refine ⟨hp',hq',?_,?_,hA.quiet,div_ne_zero hu ha,div_ne_zero hv hb,
      by decide,by decide,by decide⟩
    · change MvPolynomial.C (u/a)*focus 1 1 (2*20) (MvPolynomial.C a*reindex
        (mixed ↑(5:ℕ) ↑(1:ℕ)) (↑(2*24:ℕ)) 1 P) = _
      rw [h₁,map_mul,ramify_C,← mul_assoc,← map_mul,div_mul_cancel₀ _ ha,map_mul,ramify_C]
    change MvPolynomial.C (v/b)*focus 1 1 (3*20) (MvPolynomial.C b*reindex
      (mixed ↑(5:ℕ) ↑(1:ℕ)) (↑(3*24:ℕ)) 1 Q) = _
    rw [h₂,map_mul,ramify_C,← mul_assoc,← map_mul,div_mul_cancel₀ _ hb,map_mul,ramify_C]
  obtain ⟨M,t',hw⟩ := (pattern g.toBranch (by omega) rfl).collect hf (by decide)
  generalize hs : group (GD.unitLeading (col H)) 7 = s at t' hw
  have hc := Finset.card_pos.mpr ⟨_,hw⟩
  have hd := t'.width
  by_cases he : s.card = 2
  · obtain ⟨r,w,hrw,rfl⟩ := Finset.card_eq_two.mp he
    have hl : Bound (dir 1 6) (outer P 48 a) 288 :=
      (Cover.level (γ := 6) (B := 24) rfl (by decide) p.degrees.left p.first.bound).C_mul a
    have hr : Bound (dir 1 6) (outer Q 72 b) 432 :=
      (Cover.level (γ := 6) (B := 24) rfl (by decide) p.degrees.right p.second.bound).C_mul b
    have hm : MonicY (outer P 48 a) 48 := by
      change Bound (dir 1 (↑(6:ℕ))) _ (↑(48:ℕ)*↑(6:ℕ)) at hl
      refine ⟨hl.axis_of_level (by decide),?_⟩
      change Face 2 3 24 4 24 (outer P 48 a) (outer Q 72 b) (GD.unitLeading (col L)) J at t
      have hm' : (border (outer P 48 a)).Monic := by rw [t.first];exact t.monic.pow _
      have hd' : (border (outer P 48 a)).natDegree = 48 := by rw [t.first,natDegree_pow,t.degree]
      have hx := hm'.coeff_natDegree
      rw [hd'] at hx
      rw [hl.slice_corner,hx,map_one]
    exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,⟨hm,hl,hr,_,_,t⟩,hA,innerMap h,hrw,t'⟩
  obtain ⟨r,rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
  exact False.elim (Side.above p g.centered (k := 4) rfl (by decide) ha hb t (h := 2)
    (by decide) (d := 1) (by decide) (l := 53) (by decide) (n := 400)
    (fun u => second t' h u))

end Fourth

end J2.Seven360
