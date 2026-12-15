module

public import J2.SevenGap.Parent
public import J2.Poles.Light

/-! # Recovering the parent and both inner faces in compatible coordinates -/

@[expose] public section
noncomputable section
namespace J2.SevenGap
open Polynomial Poles Residue Moment

variable {K : Type*} [Field K] {P Q H L : Plane K} {z t : K}
    {d m M k : ℕ}

theorem gap (hp : Bound (mixed 3 1) P (↑(m*(3*d):ℕ)))
    (hp' : Bound (mixed (↑(d+3:ℕ)) 1) P (↑(m*(15*d):ℕ))) (a : K) :
    let U := MvPolynomial.C a*reindex (mixed (↑(d+3:ℕ)) 1) (↑(m*(15*d):ℕ)) 1 P
    Bound (inward d 1) U (-((d:ℤ)*↑(m*12:ℕ))) ∧
      Cluster.focus d 1 (m*12) U =
        MvPolynomial.C a*reindex (mixed 3 1) (↑(m*(3*d):ℕ)) 1 P := by
  obtain ⟨h₁,h₂⟩ := Bound.ramified_gap (u := d+3) (v := 1) (w := 3) (d := d) (m := m*12)
    hp' hp (by ring) (by omega)
  refine ⟨h₁.C_mul a,?_⟩
  rw [Cluster.focus,reindex_C_mul]
  simpa only [Nat.cast_one,Nat.cast_ofNat,ramify,zoom,pow_one,pow_zero,one_mul,subst_id] using
    congrArg (MvPolynomial.C a * ·) h₂

variable [CharZero K]

theorem input (g : Branch P Q H z 60 3 5 M 12 3 1 (3*d) 2 k)
    (s : PositiveSide P Q L 3 5 60 45 15 M 12 (d+3) 1 3 (15*d) (d+2))
    (hd : d = 1 ∨ d = 2) (hn : t ≠ 0) (ht : (col L).rootMultiplicity t = 3) :
    ∃ U V J, Parent d U V t ∧ Poles.Face 3 5 (3*d) 2 12
      (innerP d U) (innerQ d V) (GD.unitLeading (col H)) J := by
  obtain ⟨a,b,J,ha,hb,hf⟩ := Cover.face_coordinates g
  let U := MvPolynomial.C a*reindex (mixed (↑(d+3:ℕ)) 1) (↑(3*(15*d):ℕ)) 1 P
  let V := MvPolynomial.C b*reindex (mixed (↑(d+3:ℕ)) 1) (↑(5*(15*d):ℕ)) 1 Q
  have h₁ := s.chart (b := 1) s.col_ne s.col_zero (by omega)
  have hm : Chart U V 3 5 (15*d) (d+2) 12 := by
    simpa only [U,V,Nat.cast_one,Nat.cast_ofNat,centerFace,map_zero,add_zero,subst_id] using UnitGap.scale h₁ ha hb
  obtain ⟨h₃,h₄⟩ := gap (m := 3) (d := d) g.leading_left.bound s.first.bound a
  obtain ⟨h₅,h₆⟩ := gap (m := 5) (d := d) g.leading_right.bound s.second.bound b
  refine ⟨U,V,J,⟨hd,hn,?_,?_,?_,?_,h₃,h₅⟩,?_⟩
  · apply Source.swap
    obtain ⟨α,hα,he⟩ := hm.equation
    refine ⟨α,?_⟩
    rw [show 45*d = 3*(15*d) by ring,show 75*d = 5*(15*d) by ring,he]
    congr 2
    omega
  · have he := two_roots (GD.unit_monic s.col_ne) hn (a := 12) (b := 3)
      (by rw [GD.unit_degree s.col_ne,s.col_degree])
      (by rw [GD.unit_order s.col_ne,s.col_zero]) (by rw [GD.unit_order s.col_ne,ht])
    have hl := leadingCoeff_ne_zero.mpr s.col_ne
    have hh : col L = C (col L).leadingCoeff*(X^12*(X-C t)^3) := by
      rw [← he,GD.unitLeading,mul_comm (col L),← mul_assoc,← map_mul,mul_inv_cancel₀ hl,map_one,one_mul]
    obtain ⟨_,β,_,hβ,_,hq⟩ := s.powers
    refine ⟨b*β*(col L).leadingCoeff^5,by positivity,?_⟩
    unfold V
    erw [map_mul,border_C,s.second.bound.border_reindex,hq]
    change _ * col _ = _
    rw [map_mul,col_C,map_pow]
    nth_rw 1 [hh]
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul,map_zero,sub_zero,
      ← map_pow,← mul_assoc,← mul_assoc,← map_mul,← map_mul]
  · exact (Cover.level (γ := d+4) (B := 15) (by omega) (by omega) s.degrees.left
      s.first.bound).C_mul a
  · exact (Cover.level (γ := d+4) (B := 15) (by omega) (by omega) s.degrees.right
      s.second.bound).C_mul b
  change Poles.Face 3 5 (3*d) 2 12 (Cluster.focus d 1 (3*12) U) (Cluster.focus d 1 (5*12) V) _ _
  unfold U V
  rw [h₄,h₆]
  exact hf

end J2.SevenGap
