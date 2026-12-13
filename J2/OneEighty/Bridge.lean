module

public import J2.OneEighty.Wide
public import J2.OneFortyFour.Column
public import J2.Poles.Bridge
public import J2.Residue.Dilate

/-! # An eightfold root below a twelvefold center -/

@[expose] public section
noncomputable section
namespace J2.OneEighty
open Residue Poles

variable {K : Type*} [Field K] {P Q R : Plane K} {J a b : K}
  {f : Polynomial K} {i : ℕ}

structure Group (P Q : Plane K) (f : Polynomial K) (a b : K) : Prop where
  an : a ≠ 0
  bn : b ≠ 0
  monic : f.Monic
  degree : f.natDegree = 12
  root : f.rootMultiplicity 0 = 8
  other : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 1
  lowP : Bound (inward 1 1) P (-24)
  lowQ : Bound (inward 1 1) Q (-36)
  first : border (Poles.inner 24 P) = Polynomial.C a*f^2
  second : border (Poles.inner 36 Q) = Polynomial.C b*f^3

namespace Group

variable (h : Group P Q f a b)
include h

theorem step (z : K) (hi : 1 < i) :
    Group (subst (x K) (shiftY i z) P) (subst (x K) (shiftY i z) Q) f a b := by
  obtain ⟨hp,he⟩ := OneFortyFour.child_step (n := 24) h.lowP hi z
  obtain ⟨hq,hf⟩ := OneFortyFour.child_step (n := 36) h.lowQ hi z
  exact ⟨h.an,h.bn,h.monic,h.degree,h.root,h.other,hp,hq,he.trans h.first,hf.trans h.second⟩

open MvPolynomial in
theorem column (g : Bridge 12 P Q R J) :
    Eightfold.Column (C a⁻¹*Poles.inner 24 P) (C b⁻¹*Poles.inner 36 Q) f (a⁻¹*b⁻¹*J) := by
  refine ⟨h.monic,by rw [h.degree]; decide,h.root,h.other,?_,?_,
    mul_ne_zero (mul_ne_zero (inv_ne_zero h.an) (inv_ne_zero h.bn)) g.jn,?_⟩
  · rw [map_mul,border_C,h.first,← mul_assoc,← map_mul,inv_mul_cancel₀ h.an,map_one,one_mul]
  · rw [map_mul,border_C,h.second,← mul_assoc,← map_mul,inv_mul_cancel₀ h.bn,map_one,one_mul]
  rw [localJac_scale,show localJac 6 9 (Poles.inner 24 P) (Poles.inner 36 Q) = C J*x K^13 from
    g.equation h.lowP h.lowQ,← mul_assoc,← map_mul]

variable [CharZero K] [IsAlgClosed K]

theorem pole (g : Bridge 12 P Q R J) : entry R 16 29 ≠ 0 := by
  intro hr
  obtain ⟨B,V,hw,hv⟩ := g.zoom h.lowP h.lowQ hr
  have ht := hw.scale 1 one_ne_zero (inv_ne_zero h.an) b⁻¹
  have he : border B = f^2 := hw.border_of_degree (by decide) (h.monic.pow _)
    (by rw [Polynomial.natDegree_pow,h.degree]) h.an h.first
  have hx : ∀ (t : K) (L : Plane K), dilate 1 1 t L = MvPolynomial.C t*L :=
    fun _ _ => by simp [dilate]
  rw [hx,hx,hx,one_pow,inv_one,map_one,one_mul] at ht
  have hc := h.column g
  apply hc.residue_of_piece ht (he.trans hc.first.symm) (by rw [h.degree])
  rw [entry_dilate,hv,mul_zero]

theorem impossible (g : Bridge 12 P Q R J) : False := by
  obtain ⟨U,V,S,g',h',hp,hq⟩ := g.lower (h.pole g)
    (fun U V => Group U V f a b) h (fun z hi _ ht => ht.step z hi)
  exact (h'.column g').impossible
    ((OneFortyFour.child_cap (n := 24) h'.lowP hp).C_mul _)
    ((OneFortyFour.child_cap (n := 36) h'.lowQ hq).C_mul _)

end Group
end J2.OneEighty
