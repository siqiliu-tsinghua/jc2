module

public import J2.CommonRow.Lower
import J2.CommonRow.Link
import J2.OneTwentyEight.End
public import J2.Poles.SideFace
public import J2.Path.Column
import J2.Path.SingleOrbit
import J2.Residue.Select
import J2.Residue.ScaleZero

/-! # The middle index 208 and the nonzero coefficient at the axis -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Eights
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {D c m n i j l N : ℕ}

abbrev Root (P Q H : Plane K) (z : K) :=
  Branch P Q H z 96 3 4 24 8 4 1 8 3 6

abbrev Middle (P Q R : Plane K) (l : ℕ) :=
  PositiveSide P Q R 3 4 96 80 16 24 8 7 1 l 32 6

/-- At this index the original column has a single contributing root of order six. -/
theorem six (h : Root P Q H z) (ha : a ≠ 0) (hb : b ≠ 0)
    (hv : AtIndex (MvPolynomial.C a*columnAt 4 24 P)
      (MvPolynomial.C b*columnAt 4 32 Q) 24 64 10 0) : False := by
  obtain ⟨u,v,J,hu,_,hf⟩ := Cover.face_coordinates h
  have hs := hv.scale_zero (div_ne_zero hu ha) (v/b)
  rw [← mul_assoc,← map_mul,div_mul_cancel₀ _ ha,
      ← mul_assoc,← map_mul,div_mul_cancel₀ _ hb] at hs
  obtain ⟨B,W,hw,hz⟩ := hs
  obtain ⟨ho,hl⟩ := Branch.single_orbit h (l := 2) (by decide) (by decide +kernel)
  have hB := hw.border_of_degree (by decide) (hf.monic.pow 3)
    (by rw [natDegree_pow,hf.degree]) one_ne_zero (by rw [map_one,one_mul]; exact hf.first)
  have ht : (border B).rootMultiplicity (z^4) = 18 := by
    rw [hB,order_pow hf.monic.ne_zero,ho]
  have hval := hw.select ht (by decide) (by decide) (i := 10) (by decide) hf.source (by
    intro t ht _
    have hh := hl t ht
    rw [hB,order_pow hf.monic.ne_zero]
    constructor <;> omega)
  rw [hz] at hval
  exact OneTwentyEight.nonzero (hf.chart ho (by decide)) hval

def AtOrigin (P Q : Plane K) : Prop := Value P Q 24 400 37 0 → False

omit [CharZero K] [IsAlgClosed K] in
theorem AtOrigin.shift (h : AtOrigin P Q) (z : K) (hi : 0 < i) :
    AtOrigin (subst (x K) (shiftY i z) P) (subst (x K) (shiftY i z) Q) := by
  intro hv
  apply h
  simpa [shiftY,subst_subst,subst_id] using hv.shift (by decide) hi (-z)

theorem original (h : Root P Q H z) (s : Middle P Q R l) (ha : a ≠ 0) (hb : b ≠ 0) :
    AtOrigin (MvPolynomial.C a*columnAt 7 96 P) (MvPolynomial.C b*columnAt 7 128 Q) := by
  intro hv
  obtain ⟨hp,hu⟩ := adjacent (r := 3) (D := 32) (d := 8) (B := 8) (v := 7) (u := 4)
    (a := 3) s.first.bound h.leading_left.bound rfl rfl a
  obtain ⟨hq,hw⟩ := adjacent (r := 4) (D := 32) (d := 8) (B := 8) (v := 7) (u := 4)
    (a := 3) s.second.bound h.leading_right.bound rfl rfl b
  have hh := hv.next (by decide) (by decide : 0 < 3) (by decide : 0 < 1) hp hq
    (j := 10) (M := 64) (by decide) (by decide)
  apply six h ha hb
  rw [← hu,← hw]
  exact hh

theorem input (h : Root P Q H z) (s : Middle P Q R l)
    (hz : (GD.unitLeading (col R)).rootMultiplicity 0 = 8) :
    ∃ U V J, Exterior 3 4 32 6 16 208 2 U V (GD.unitLeading (col R)) J ∧
      AtOrigin U V ∧ Level (dir 1 2) U 48 ∧ Level (dir 1 2) V 64 := by
  obtain ⟨a,b,J,ha,hb,g⟩ := s.coordinates
  obtain ⟨i,hi⟩ := CommonRow.index g (z := 0) (by omega) (by omega)
  obtain ⟨j,hj,he⟩ := hi.link (a := 3) h s.first.bound s.second.bound ha hb hz rfl rfl
    (by decide) 2
  rw [show candidates 2 3 4 8 3 [6] = [52] by decide +kernel,List.mem_singleton] at hj
  obtain rfl : i = 208 := by omega
  have ht : Exterior 3 4 32 6 16 208 2 (MvPolynomial.C a*columnAt 7 96 P)
      (MvPolynomial.C b*columnAt 7 128 Q) (GD.unitLeading (col R)) J :=
    ⟨g,hi,rfl,by decide,⟨0,by omega,by omega⟩,by intro j h₁ h₂ h₃; omega⟩
  have hl := (Cover.level (u := 7) (v := 1) (B := 16) (D := 32) (γ := 8)
    rfl rfl h.degrees.left s.first.bound).C_mul a
  obtain ⟨U,V,hh⟩ := ht.lower AtOrigin (fun z hi h => h.shift z (by omega))
    (original h s ha hb) (by decide) hl
  exact ⟨U,V,J,hh⟩

end J2.ThreeEightyFour.Eights
