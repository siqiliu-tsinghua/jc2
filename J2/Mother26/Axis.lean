module

public import J2.Mother26.Contacts
public import J2.Residue.ReadZoom
public import J2.Residue.RationalWeight

/-! # The test numerators at the sixfold root

The original bound excludes integer translations of orders one and two.
Thus the bound of slope 5/2 holds in the original coordinates, in which the
test numerators will be constructed. -/

@[expose] public section
noncomputable section
namespace J2.Mother26
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q U V F : Plane K} {f : K[X]} {a J v : K}

private theorem preserve (h : Shifts 1 1 32 12 P P U V) (hp : Bound (inward 3 1) P (-32)) :
    Bound (inward 3 1) U (-32) ∧
    (Bound (inward 5 2) U (-60) → Bound (inward 5 2) P (-60)) := by
  induction h with
  | refl => exact ⟨hp,id⟩
  | @push U V H i z _ t _ s hz ih =>
    have hi : 3 ≤ i := by
      obtain ⟨u,hu,he⟩ := full_multiplicity (s.col_ne t.bp) (s.degree t.bp) hz
      obtain ⟨b,_,hb,_,hf,_⟩ := s.powers
      have hn : (col (front U (1*12) i 1)).coeff 0 ≠ 0 := by
        rw [hf,pow_one,map_mul,col_C,he,coeff_zero_eq_eval_zero]
        simp [hb,hu,s.nonzero_center t.bp hz]
      obtain ⟨m,hm,h₀⟩ := profile_hit hn
      obtain ⟨hw,hl⟩ := mem_face_iff.mp hm
      have hh := ih.1 _ hw
      rw [wt_inward,h₀] at hh hl
      norm_num at hh hl
      omega
    refine ⟨ih.1.subst (bound_x _ _) (bound_shiftY (by simp; omega) z),?_⟩
    intro hh
    apply ih.2
    simpa [shiftY,subst_subst,subst_id] using
      hh.subst (bound_x _ _) (bound_shiftY (n := i) (by simp; omega) (-z))

variable [CharZero K] [IsAlgClosed K]

theorem Frame.lower (h : Frame P Q f a J) : Bound (inward 5 2) P (-60) := by
  have hp : Starts (center 0 P) 12 := row_center_starts
    (h.first.trans_ne (pow_ne_zero _ h.monic.ne_zero)) (by
      rw [h.first,order_pow h.monic.ne_zero,h.axis])
  obtain ⟨U,path,_,hb⟩ := GD.unit_until (E := 32) (F := 48) (c := 2) (L := 30)
    hp (by decide) (by decide) ((h.centered 0).trans (mul_comm _ _)) (by simpa using h.jn)
    (by decide) (by decide +kernel)
  simp [center,subst_id] at path
  apply (preserve path h.leftLow).2
  intro m hm
  have := hb m hm
  rw [wt_inward] at this ⊢
  norm_num at this
  omega

theorem Frame.origin (h : Frame P Q f a J) (hd : x K^19 ∣ zoom 5 2 F)
    (hv : Value P (F*Q) 12 256 28 v) : v = 0 := by
  obtain ⟨W,hw⟩ := hd
  have hp : Bound (inward ↑(5:ℕ) ↑(2:ℕ)) P (-((↑(5:ℕ):ℤ)*↑(12:ℕ))) := h.lower
  obtain ⟨B,R,hr,he⟩ := hv.zoom_to (by decide) (by decide : 0 < 5) (by decide : 0 < 2)
    hp (n := 19) (W := W*zoom 5 2 Q) (by rw [map_mul,hw,mul_assoc])
    (j := 92) (M := 160) (by decide) (by decide)
  have hs : Source (focus 5 2 12 P) (zoom 5 2 Q) 4 96 (-1) :=
    h.source.change (by decide) (by decide : 5*12 ≤ 2*(2*16)) hp
  have hq : RationalSource (focus 5 2 12 P) (W*zoom 5 2 Q) 4 96 (-1) :=
    ⟨_,1,4,by decide,(pow_one _).symm,rfl,hs.multiple _⟩
  by_contra hn
  have := hr.rational_global (by decide) (by decide : 92+2*4 < 160)
    (he.trans_ne hn) hq (by decide)
  omega

end J2.Mother26
