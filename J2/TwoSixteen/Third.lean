module

public import J2.Eightfold.Mark
public import J2.Path.SideExpansion
public import J2.Residue.RamifiedGap
public import J2.Cover.Full

/-! # A pole bound for the three eightfold tracks of height eighteen -/

@[expose] public section
noncomputable section
namespace J2.TwoSixteen
open Polynomial Residue Eightfold

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L R : Plane K} {z : K} {A : Polynomial K} {M B u v c : ℕ}

/-- The distinguished finite place contributes a pole of order at most three. -/
def Third (r d : Polynomial K) : Prop :=
  r ≠ 0 ∧ d.rootMultiplicity 0 ≤ r.rootMultiplicity 0 + 3

theorem direct (h : Branch P Q H z 72 2 3 51 18 3 1 3 2 8)
    (hp : Top (axis 1) P 36) (hr : Fraction P Q 36 A R) (hd : A*slice P 36 ≠ 0) :
    Third (slice R 35) (A*slice P 36) := by
  obtain ⟨a,b,J,ha,hb,hf⟩ := Cover.face_coordinates h
  have hm := mark h (by decide) (by decide) (by decide +kernel)
  have ht : (slice (MvPolynomial.C a*reindex (mixed ↑(3:ℕ) ↑(1:ℕ)) (↑(2*3:ℕ)) 1 P) 36).eval 0 = 1 := by
    rw [slice_border,hf.first,← (show ((GD.unitLeading (col H))^2).natDegree = 36 by
      rw [natDegree_pow,hf.degree]),coeff_natDegree,(hf.monic.pow 2).leadingCoeff]
  obtain ⟨T,W,hw,hT,hx⟩ := hr.cover hp (by decide) (by decide : 0 < 1)
    h.leading_left.bound h.leading_right.bound ha hb (e := 6) rfl (N := 30) (by decide)
    (ht.trans_ne one_ne_zero)
  rw [ht,map_one,one_mul] at hT
  have h₁ : X^3 ∣ slice W 35 := X_pow_dvd_iff.mpr fun i hi => by
    rw [slice_coeff]
    exact earlier hf hm hw hi
  have h₂ : (slice W 35).coeff 3 ≠ 0 := by
    rw [slice_coeff]
    exact third hf hm hw hT.symm
  obtain ⟨h₃,h₄⟩ := hx.ramified_order (by decide) hd (by decide : 3 < 30) h₁ h₂
  rw [show 36-1 = 35 from rfl] at h₄
  exact ⟨h₃,by omega⟩

omit [CharZero K] [IsAlgClosed K] in
private theorem gap {d n : ℕ} (a : K)
    (hs : Bound (mixed u v) P (↑(d*18:ℕ)))
    (hw : Bound (mixed ↑(3:ℕ) ↑(1:ℕ)) P (↑(d*3:ℕ)))
    (he : d*18 = v*(d*3)+1*n) (hg : u = v*3+1) :
    let U := MvPolynomial.C a*reindex (mixed u v) (↑(d*18:ℕ)) 1 P
    Bound (inward ↑(1:ℕ) ↑(1:ℕ)) U (-((↑(1:ℕ):ℤ)*n)) ∧
    reindex (inward ↑(1:ℕ) ↑(1:ℕ)) (-((↑(1:ℕ):ℤ)*n)) 1 U =
      ramify v (MvPolynomial.C a*reindex (mixed ↑(3:ℕ) ↑(1:ℕ)) (↑(d*3:ℕ)) 1 P) := by
  obtain ⟨h₁,h₂⟩ := hs.ramified_gap (w := 3) (d := 1) (m := n) hw he hg
  refine ⟨h₁.C_mul _,?_⟩
  rw [reindex_C_mul,map_mul,ramify_C]
  exact congrArg (MvPolynomial.C a * ·) h₂

theorem intermediate (h : Branch P Q H z 72 2 3 M B 3 1 3 2 8)
    (s : PositiveSide P Q L 2 3 72 54 18 M B u v 3 18 c)
    (hv : v = 1 ∨ v = 2) (hu : u = v*3+1)
    (hm : Mark B (GD.unitLeading (col H)) (z^3))
    (hp : Top (axis 1) P 36) (hr : Fraction P Q 36 A R) (hd : A*slice P 36 ≠ 0) :
    Third (slice R 35) (A*slice P 36) := by
  obtain ⟨a,b,J,ha,hb,hf⟩ := Cover.face_coordinates h
  have hb' := s.rise
  have hc := s.source
  have hv' := s.vp'
  obtain ⟨T,W,hw,h0,hl,hsrc,hx⟩ :=
    s.expansion hp hr ha hb (e := 18+u) (by omega) (N := 160) (by decide)
  let U := MvPolynomial.C a*reindex (mixed u v) (↑(2*18:ℕ)) 1 P
  let V := MvPolynomial.C b*reindex (mixed u v) (↑(3*18:ℕ)) 1 Q
  have hz (i : ℕ) (hi : i ≤ 19) : Value U V (2*B) 160 i (entry W i 35) := by
    refine hw.select_zero h0 (by omega) (by omega) (by omega) hsrc ?_
    intro t ht _
    have hh := hl t ht
    constructor
    · exact_mod_cast (Nat.mul_le_mul (show c ≤ 5 by omega) hh).trans (by decide : 5*(2*3) ≤ 2*18)
    · have ht' : (↑((border T).rootMultiplicity t):ℤ) ≤ 6 := by omega
      have hi' : (↑(2*18:ℕ):ℤ)+i-↑(3*18:ℕ) ≤ 1 := by omega
      have hp := mul_le_mul_of_nonneg_right hi' (Int.natCast_nonneg ((border T).rootMultiplicity t))
      rw [one_mul] at hp
      omega
  obtain ⟨h₁,h₂⟩ := gap (n := 2*B) a s.first.bound h.leading_left.bound (by omega) hu
  obtain ⟨h₃,h₄⟩ := gap (n := 3*B) b s.second.bound h.leading_right.bound (by omega) hu
  have hp' : 0 < 2*B := by omega
  have h₅ : X^19 ∣ slice W 35 := by
    refine X_pow_dvd_iff.mpr fun i hi => ?_
    rw [slice_coeff]
    refine (hz i hi.le).below hp' (by decide : 0 < 1) hv' (by decide : 3 ≤ 30)
      h₁ h₃ h₂ h₄ (by omega) (by omega) ?_ ?_ (fun _ _ hw j hj => earlier hf hm hw hj)
    · rw [hf.first]; exact hf.monic.pow _
    · rw [hf.first,natDegree_pow,hf.degree]
  have h₆ : (slice W 35).coeff 19 ≠ 0 := by
    rw [slice_coeff]
    have hn := (hz 19 le_rfl).next hp' (by decide : 0 < 1) (by decide : 0 < 1) h₁ h₃
      (j := v*3) (M := v*30) (by omega) (by omega)
    rw [h₂,h₄] at hn
    exact ramified_third hf hm hv' hn
  obtain ⟨h₇,h₈⟩ := hx.ramified_order hv' hd (by decide : 19 < 160) h₅ h₆
  rw [show 2*18-1 = 35 from rfl,show 2*18 = 36 from rfl] at h₈
  refine ⟨h₇,?_⟩
  rcases hv with rfl|rfl <;> omega

end J2.TwoSixteen
