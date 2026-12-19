module

public import J2.ThreeEightyFour.TriadVariation

/-! # The two leading rows of the unscaled small output at either site -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Triad
open Polynomial GD Poles Residue LightJet

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S U V T : Plane K} {A B f g : K[X]} {i j k n m : ℕ} {z w J a b c d u v : K}

structure Corner (P : Plane K) (p : Place K) : Prop where
  zn : p.z ≠ 0
  bound : Bound (mixed 8 3) (translateX p.a P) 24
  low : Bound (inward 3 2) (p.move (outer 24 (translateX p.a P))) (-45)
  trace : ∃ (A : K[X]) (u : K), A.natDegree = 15 ∧
    p.Trace P (-3) A (C u*derivative A)

theorem Site.corner (h : Site (translateX a P) (translateX a Q)) :
    ∃ p : Place K, p.a = a ∧ Corner P p := by
  obtain ⟨H,z,h⟩ := h
  obtain ⟨u,v,J,hu,hv,hf⟩ := Cover.face_coordinates h
  obtain ⟨w,hw,ho,_⟩ := Cover.orbit h
  let F := outer 24 (translateX a P)
  let R := outer 32 (translateX a Q)
  have hc : Chart (center w F) (center w (MvPolynomial.C v*R)) 3 4 8 5 5 := by
    have ht := (hf.chart (ho w rfl) (by decide)).C_mul (inv_ne_zero hu)
    have he : MvPolynomial.C u⁻¹ * center w (MvPolynomial.C u*F) = center w F := by
      rw [map_mul,center,subst_C,← mul_assoc,← map_mul,inv_mul_cancel₀ hu,map_one,one_mul]
    erw [he] at ht
    exact ht
  obtain ⟨U,V,path,h',t⟩ := hc.forced (by decide +kernel)
    (by decide : Nat.Coprime 3 2) (by decide)
  obtain ⟨e,rfl,rfl⟩ := Sixfold.linear path t (by decide)
  let p : Place K := ⟨a,w,e⟩
  have hp : Bound (mixed 8 3) (translateX p.a P) 24 := h.leading_left.bound
  refine ⟨p,rfl,hw,hp,t.first,?_⟩
  obtain ⟨L,hL,he⟩ := h'.equation
  obtain ⟨hd,c,hc⟩ := angular_first h'.first t.first t.second he hL
  exact ⟨_,c,hd,24,45,_,hp,by decide,zoom_eq (m := 45) t.first,rfl,hc⟩

theorem Pair.corners (h : Pair P Q b) :
    ∃ p q : Place K, p.a = 0 ∧ q.a = b ∧ Corner P p ∧ Corner P q := by
  have ht : Site (translateX 0 P) (translateX 0 Q) := by simpa [translateX] using h.left
  obtain ⟨p,hp,ha⟩ := ht.corner
  obtain ⟨q,hq,hb⟩ := h.right.corner
  exact ⟨p,q,hp,hq,ha,hb⟩

end J2.ThreeEightyFour.Triad
