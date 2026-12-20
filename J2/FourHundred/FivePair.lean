module

public import J2.UnitGap.Input
public import J2.CommonRow.Ramified
public import J2.FourHundred.Table

/-! # Extracting the two fivefold charts and their slope-five refinement -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.Five
open Polynomial Poles Residue Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N : ℕ} {w : Weight} {L : ℤ}

structure Pair (z : K) (f : Polynomial K) (J : K) (P Q : Plane K) : Prop where
  nz : z ≠ 0
  main : Chart P Q 3 5 30 9 5
  side : Chart (center z P) (center z Q) 3 5 30 9 5
  degree : (border P).natDegree = 30
  left : Bound (inward 5 1) P (-75)
  right : Bound (inward 5 1) Q (-125)
  inner : Face 3 5 5 4 5 (focus 5 1 15 P) (focus 5 1 25 Q) f J

theorem Pair.ord (h : Pair z f J P Q) : (border P).rootMultiplicity 0 = 15 := by
  rw [row_order_zero,h.main.first.ord]

theorem Pair.border_form (h : Pair z f J P Q) :
    ∃ a : K, a ≠ 0 ∧ border P = C a*((X-C 0)^15*(X-C z)^15) := by
  have hn := h.main.first.ne
  have ha := leadingCoeff_ne_zero.mpr hn
  have ht : (border P).rootMultiplicity z = 15 := by
    have hh : (border (center z P)).rootMultiplicity 0 = 15 := by
      rw [row_order_zero,h.side.first.ord]
    rw [border_center,rootMultiplicity_eq_natTrailingDegree,map_zero,add_zero,comp_X,
      ← rootMultiplicity_eq_natTrailingDegree] at hh
    exact hh
  refine ⟨_,ha,?_⟩
  have he := two_roots (GD.unit_monic hn) h.nz (a := 15) (b := 15)
    (by rw [GD.unit_degree hn,h.degree]) (by rw [GD.unit_order hn,h.ord])
    (by rw [GD.unit_order hn,ht])
  rw [map_zero,sub_zero,← he,GD.unitLeading,mul_comm (border P),← mul_assoc,← map_mul,
    mul_inv_cancel₀ ha,map_one,one_mul]

variable [CharZero K] [IsAlgClosed K]

theorem input (g : Routed P Q H z 3 5 70 10 20 5 5 1 5 4 2 ⟨70,10,[(⟨70,10,10,1,10⟩,[5])]⟩) :
    ∃ U V t J, Pair t (GD.unitLeading (col H)) J U V ∧
      Level (dir 1 11) U 30 ∧ Level (dir 1 11) V 50 := by
  obtain ⟨_,_,h⟩ := g.legs
  obtain ⟨L,l,t,s,hn,ht⟩ := UnitGap.point h.head (i := 5) (by simp)
  have he : 10 = 5+1*l := s.rise
  have hl : l = 5 := by omega
  subst l
  change PositiveSide P Q L 3 5 80 70 10 20 5 10 1 5 30 9 at s
  obtain ⟨a,b,J,ha,hb,hf⟩ := Cover.face_coordinates g.toBranch
  let U := MvPolynomial.C a*reindex (mixed 10 1) 90 1 P
  let V := MvPolynomial.C b*reindex (mixed 10 1) 150 1 Q
  have h₁ := s.chart (b := 1) s.col_ne s.col_zero (by decide)
  have h₂ := s.chart (b := 1) s.col_ne ht (by decide)
  obtain ⟨h₃,h₄⟩ := CommonRow.gap (a := 5) (B := 5) s.first.bound g.leading_left.bound rfl rfl a
  obtain ⟨h₅,h₆⟩ := CommonRow.gap (a := 5) (B := 5) s.second.bound g.leading_right.bound rfl rfl b
  have hg : Pair t (GD.unitLeading (col H)) J U V := by
    refine ⟨hn,?_,?_,?_,h₃,h₅,?_⟩
    · simpa only [centerFace,map_zero,add_zero,subst_id,Nat.cast_mul,Nat.cast_ofNat,
        Nat.cast_one,show (3:ℤ)*30=90 from rfl,show (5:ℤ)*30=150 from rfl]
        using UnitGap.scale h₁ ha hb
    · simp only [center,U,V,map_mul,subst_C]
      exact UnitGap.scale h₂ ha hb
    · obtain ⟨α,_,hα,_,hp,_⟩ := s.powers
      have hh : border U = C (a*α)*(col L)^3 := by
        unfold U
        erw [map_mul,border_C,s.first.bound.border_reindex,hp]
        change _ * col _ = _
        rw [map_mul,col_C,map_pow,← mul_assoc,← map_mul]
      rw [hh,natDegree_C_mul (mul_ne_zero ha hα),natDegree_pow,s.col_degree]
    change Face 3 5 5 4 5 (focus 5 1 (3*5) (MvPolynomial.C a*reindex (mixed 10 1)
      (↑(3*30:ℕ)) 1 P)) (focus 5 1 (5*5) (MvPolynomial.C b*reindex (mixed 10 1)
        (↑(5*30:ℕ)) 1 Q)) _ _
    erw [h₄,h₆]
    simpa only [columnAt,Nat.cast_one,ramify,zoom,pow_one,pow_zero,one_mul,subst_id,AlgHom.id_apply] using hf
  exact ⟨U,V,t,J,hg,
    (Cover.level (γ := 11) (B := 10) rfl rfl s.degrees.left s.first.bound).C_mul a,
    (Cover.level (γ := 11) (B := 10) rfl rfl s.degrees.right s.second.bound).C_mul b⟩

end J2.FourHundred.Five
