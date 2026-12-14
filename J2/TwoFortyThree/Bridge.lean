module

public import J2.TwoSixteen.Third
public import J2.Path.Apply
public import J2.Residue.Ceiling

/-! # The third coefficient across the intermediate side of slope 13/3 -/

@[expose] public section
noncomputable section
namespace J2.TwoFortyThree
open Residue Eightfold

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L : Plane K} {z : K}

open MvPolynomial in
omit [CharZero K] [IsAlgClosed K] in
private theorem gap {d n : ℕ} (a : K)
    (hs : Bound (mixed 13 3) P (↑(d*45:ℕ)))
    (hw : Bound (mixed ↑(3:ℕ) ↑(1:ℕ)) P (↑(d*3:ℕ)))
    (he : d*45 = 3*(d*3)+4*n) :
    let U := C a*reindex (mixed 13 3) (↑(d*45:ℕ)) 1 P
    Bound (inward 4 1) U (-((4:ℤ)*n)) ∧
    reindex (inward 4 1) (-((4:ℤ)*n)) 1 U =
      ramify 3 (C a*reindex (mixed ↑(3:ℕ) ↑(1:ℕ)) (↑(d*3:ℕ)) 1 P) := by
  obtain ⟨h₁,h₂⟩ := Bound.ramified_gap (w := 3) (d := 4) (m := n)
    (u := 13) (v := 3) hs hw (by exact_mod_cast he) rfl
  refine ⟨h₁.C_mul _,?_⟩
  rw [reindex_C_mul,map_mul,ramify_C]
  exact congrArg _ h₂

theorem bridge (h : Branch P Q H z 81 2 3 24 9 3 1 3 2 8)
    (hc : Centered P Q 2 3 63 18 63)
    (s : PositiveSide P Q L 2 3 81 63 18 24 9 13 3 3 45 10) : False := by
  obtain ⟨S,g⟩ := hc.toNormal.horizontal_data
  have hp : Top (axis 1) P 36 := g.minimal.horizontal g.left
  have hq : Top (axis 1) Q 54 := g.minimal.horizontal_right g.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (by decide) hq.bound
  have hs : slice P 36 ≠ 0 := g.top_orders.1
  have hn := pow_ne_zero n hs
  have hm := mark h (by decide) (by decide) (by decide +kernel)
  obtain ⟨a,b,J,ha,hb,hf⟩ := Cover.face_coordinates h
  obtain ⟨T,W,hw,h0,hl,hsrc,hx⟩ :=
    s.expansion hp hr ha hb (e := 58) rfl (N := 300) (by decide)
  let U := MvPolynomial.C a*reindex (mixed 13 3) 90 1 P
  let V := MvPolynomial.C b*reindex (mixed 13 3) 135 1 Q
  have hz (i : ℕ) (hi : i ≤ 49) : Value U V 18 300 i (entry W i 35) := by
    refine hw.select_zero h0 (by decide) (by decide) (by omega) hsrc ?_
    intro t ht _
    have hh := hl t ht
    constructor
    · omega
    have hy := mul_le_mul_of_nonneg_right
      (show (↑(2*45:ℕ):ℤ)+i-↑(3*45:ℕ) ≤ 4 by omega)
        (Int.natCast_nonneg ((border T).rootMultiplicity t))
    omega
  obtain ⟨h₁,h₂⟩ := gap (d := 2) (n := 18) a s.first.bound h.leading_left.bound rfl
  obtain ⟨h₃,h₄⟩ := gap (d := 3) (n := 27) b s.second.bound h.leading_right.bound rfl
  have h₅ : Polynomial.X^49 ∣ slice W 35 := by
    refine Polynomial.X_pow_dvd_iff.mpr fun i hi => ?_
    rw [slice_coeff]
    refine (hz i hi.le).below (by decide) (by decide : 0 < 4) (by decide : 0 < 3)
      (by decide : 3 ≤ 30) h₁ h₃ h₂ h₄ (by omega) (by decide) ?_ ?_
      (fun _ _ hw j hj => earlier hf hm hw hj)
    · rw [hf.first]; exact hf.monic.pow _
    · rw [hf.first,Polynomial.natDegree_pow,hf.degree]
  have h₆ : (slice W 35).coeff 49 ≠ 0 := by
    rw [slice_coeff]
    have ht := (hz 49 le_rfl).next (by decide) (by decide : 0 < 4) (by decide : 0 < 1)
      h₁ h₃ (j := 9) (M := 90) rfl (by decide)
    dsimp only [U,V] at ht
    norm_num only [Nat.cast_ofNat] at ht h₂ h₄
    rw [h₂,h₄] at ht
    exact ramified_third hf hm (by decide : 0 < 3) ht
  obtain ⟨h₇,h₈⟩ := hx.ramified_order (by decide) (mul_ne_zero hn hs) (by decide : 49 < 300) h₅ h₆
  exact g.single_strict (g.only_center hc (by decide)) hr hn h₇ (k := 3) (by omega)
    (by decide) (by decide)

theorem first (g : Routed P Q H z 2 3 63 18 24 9 3 1 3 2 8
    ⟨63,9,[(⟨63,18,13,3,9⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have he : 18 = 9+3*l := s.rise
  have hl : l = 3 := by omega
  subst l
  exact bridge g.toBranch g.centered s

end J2.TwoFortyThree
