module

public import J2.ElevenLink.Local
public import J2.Path.SideValues
public import J2.Residue.CrossingShift

/-! # Transferring the third residue through the two upper sides -/

@[expose] public section
noncomputable section
namespace J2.ElevenLink
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H T R L : Plane K} {f g : Polynomial K} {z J w : K}
    {M B v u c i j l m n : ℕ}

/-- In both cases the inward step is one. The third residue is at
index 19 before crossing the side, independently of the ramification. -/
theorem link (h : Branch P Q H z 72 3 4 M B 3 1 3 2 11)
    (s : PositiveSide P Q L 3 4 72 54 18 M B u v 3 18 c)
    (hu : u = v*3+1) (he : 18 = v*3+B) (hc : c*3 ≤ 18)
    (hm : Mark B (GD.unitLeading (col H)) (z^3))
    (hp : Top (axis 1) P 54) (hr : Fraction P Q 54 g R)
    (hn : g*slice P 54 ≠ 0) :
    slice R 53 ≠ 0 ∧ (g*slice P 54).rootMultiplicity 0 ≤ (slice R 53).rootMultiplicity 0+3 := by
  obtain ⟨a,e,J,ha,hv,hf⟩ := Cover.face_coordinates h
  have hB := hm.size
  have hv' := s.vp'
  obtain ⟨T,W,hw,h0,_,hsrc,hx⟩ :=
    s.expansion hp hr ha hv (e := 18+u) (by omega) (N := 500) (by decide)
  let U := MvPolynomial.C a*reindex (mixed u v) (↑(3*18:ℕ)) 1 P
  let V := MvPolynomial.C e*reindex (mixed u v) (↑(4*18:ℕ)) 1 Q
  have hz (i : ℕ) (hi : i ≤ 19) : Value U V (3*B) 500 i (entry W i 53) := by
    exact s.select ha hv rfl rfl hw h0 hsrc (by omega) (by omega) hi (by decide)
      (by omega) (SideVanish.light hc)
  obtain ⟨h₁,h₂⟩ := s.first.bound.ramified_gap (w := 3) (d := 1) (m := 3*B)
    h.leading_left.bound (by omega) hu
  obtain ⟨h₃,h₄⟩ := s.second.bound.ramified_gap (w := 3) (d := 1) (m := 4*B)
    h.leading_right.bound (by omega) hu
  have hp' : 0 < 3*B := by omega
  have h₅ : X^19 ∣ slice W 53 := by
    refine X_pow_dvd_iff.mpr fun i hi => ?_
    rw [slice_coeff]
    refine (hz i hi.le).below hp' (by decide : 0 < 1) hv' (by decide : 3 ≤ 40)
      (h₁.C_mul a) (h₃.C_mul e) ?_ ?_ (by omega) (by omega) ?_ ?_
      (fun _ _ hw j hj => early hf hm hw hj)
    · rw [reindex_C_mul,h₂,map_mul,ramify_C,Nat.cast_one]
    · rw [reindex_C_mul,h₄,map_mul,ramify_C,Nat.cast_one]
    · rw [hf.first]; exact hf.monic.pow _
    · rw [hf.first,natDegree_pow,hf.degree]
  have h₆ : (slice W 53).coeff 19 ≠ 0 := by
    rw [slice_coeff]
    have ht := (hz 19 le_rfl).next hp' (by decide : 0 < 1) (by decide : 0 < 1)
      (h₁.C_mul a) (h₃.C_mul e) (j := v*3) (M := v*40) (by omega) (by omega)
    simp only [Nat.cast_one] at hf ht h₂ h₄
    rw [reindex_C_mul,reindex_C_mul,h₂,h₄,← ramify_C v a,← ramify_C v e,
      ← map_mul,← map_mul] at ht
    exact ramified hf hm hv' ht
  obtain ⟨hs,hx⟩ := hx.ramified_order hv' hn (by decide : 19 < 500) h₅ h₆
  refine ⟨hs,Nat.le_of_mul_le_mul_left ?_ hv'⟩
  rw [mul_add]
  norm_num at hx
  omega

end J2.ElevenLink
