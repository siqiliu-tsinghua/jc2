module

public import J2.NestedSevens.Complete

/-! # A corrected pair retaining the common index under exterior shears -/

@[expose] public section
noncomputable section
namespace J2.NestedSevens
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] {P Q H T U V W : Plane K} {f g : K[X]} {J z w v : K}
  {k : ℕ}

structure Ready (P Q : Plane K) (f : K[X]) (J z v : K) : Prop extends Frame P Q f J z where
  start : ∃ g, First (tail v P Q) 58 g

theorem expansion (v : K) :
    Expansion 2 3 (fun D P Q => Q^2-P^3-MvPolynomial.C v*(x K^(4*D)*P)) := by
  simpa only [pow_one,pow_zero,mul_one] using
    Expansion.sub (r := 2) (s := 3) (u := 1) (v := 0) (k := 4) .base (by decide) rfl v

theorem Ready.shear (h : Ready P Q f J z v) (hk : 0 < k) (b : K) :
    Ready (subst (x K) (shiftY k b) P) (subst (x K) (shiftY k b) Q) f J z v := by
  obtain ⟨g,e⟩ := h.start
  obtain ⟨W,hw,hh⟩ := e.eq
  refine ⟨⟨⟨h.left,h.right,h.coprime,h.dp,h.bound,h.monic,h.degree,h.clock,?_,?_,h.jn,?_⟩,
    h.nz,h.first_site,h.second_site⟩,g,e.ne,subst (x K) (shiftY k b) W,?_,(border_shear W hk b).trans hh⟩
  · exact (border_shear P hk b).trans h.first
  · exact (border_shear Q hk b).trans h.second
  · rw [localJac_subst_y,h.equation]
    simp [shiftY,x,y]
  have hs := (expansion v).move P Q (shiftY k b) 14
  change _ = subst (x K) (shiftY k b) (tail v P Q) at hs
  rw [hw,map_mul,map_pow,subst_x] at hs
  exact hs

variable [CharZero K]

theorem Frame.prepare (h : Frame P Q f J z) (hp : Level (dir 1 9) P 28)
    (hi : Index 2 3 14 63 P Q f 58) :
    ∃ U V v, Ready U V f J z v ∧ Level (dir 1 9) U 28 := by
  obtain ⟨_,_,e,ht,_⟩ := hi.witness
  obtain ⟨l,t,u,d,hh⟩ := complete e ht
  have hf : Face 2 3 14 7 14 (left l P) (right t u P Q) f J := by
    refine ⟨h.left,h.right,h.coprime,h.dp,h.bound,h.monic,h.degree,h.clock,?_,?_,h.jn,
      (equation P Q l t u).trans h.equation⟩
    · simp [left,h.first]
    simp [right,h.second]
  exact ⟨_,_,d,⟨⟨hf,h.nz,h.first_site,h.second_site⟩,_,hh⟩,
    Bound.sub hp ((((bound_x K (dir 1 9)).pow 28).C_mul l).mono (by decide))⟩

theorem Ready.common [IsAlgClosed K] (h : Ready P Q f J z v) :
    Index 2 3 14 63 P Q f 58 := by
  obtain ⟨g,he⟩ := h.start
  have hc : CommonRow.Column 2 3 14 63 P Q f := by
    refine ⟨by decide,by decide,by decide,h.monic.ne_zero,⟨0,?_,?_⟩,
      ⟨1,one_ne_zero,by rw [map_one,one_mul,h.first]⟩,
      ⟨1,one_ne_zero,by rw [map_one,one_mul,h.second]⟩,J,h.jn,h.equation⟩
    · rw [h.first_site]; decide
    rw [h.first_site,h.degree]; decide
  exact ⟨by decide,by decide,fun _ => by decide,_,g,expansion v,he,hc.law (expansion v) he⟩

end J2.NestedSevens
