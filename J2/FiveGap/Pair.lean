module

public import J2.UnitGap.Input

/-! # Extracting the two fivefold charts and their unit-slope refinement -/

@[expose] public section
noncomputable section
namespace J2.FiveGap
open Polynomial Poles Residue Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N : ℕ} {w : Weight} {L : ℤ}

structure Pair (z : K) (f : Polynomial K) (J : K) (P Q : Plane K) : Prop where
  nz : z ≠ 0
  main : Chart P Q 3 5 10 5 5
  side : Chart (center z P) (center z Q) 3 5 10 5 5
  degree : (border P).natDegree = 30
  left : Bound (inward 1 1) P (-15)
  right : Bound (inward 1 1) Q (-25)
  inner : Face 3 5 5 4 5 (focus 1 1 15 P) (focus 1 1 25 Q) f J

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

theorem input (g : Routed P Q H z 3 5 50 10 20 5 5 1 5 4 2 ⟨50,10,[(⟨50,10,6,1,10⟩,[5])]⟩) :
    ∃ U V t J, Pair t (GD.unitLeading (col H)) J U V ∧
      Level (dir 1 7) U 30 ∧ Level (dir 1 7) V 50 := by
  obtain ⟨_,_,h⟩ := g.legs
  obtain ⟨L,l,t,s,hn,ht⟩ := UnitGap.point h.head (i := 5) (by simp)
  have he : 10 = 5+1*l := s.rise
  have hl : l = 5 := by omega
  subst l
  change PositiveSide P Q L 3 5 60 50 10 20 5 6 1 5 10 5 at s
  obtain ⟨a,b,J,ha,hb,hf⟩ := Cover.face_coordinates g.toBranch
  let U := MvPolynomial.C a*reindex (mixed 6 1) 30 1 P
  let V := MvPolynomial.C b*reindex (mixed 6 1) 50 1 Q
  have h₁ := s.chart (b := 1) s.col_ne s.col_zero (by decide)
  have h₂ := s.chart (b := 1) s.col_ne ht (by decide)
  obtain ⟨h₃,h₄⟩ := UnitGap.gap (D := 5) (k := 5) (m := 3) g.leading_left.bound s.first.bound a
  obtain ⟨h₅,h₆⟩ := UnitGap.gap (D := 5) (k := 5) (m := 5) g.leading_right.bound s.second.bound b
  have hg : Pair t (GD.unitLeading (col H)) J U V := by
    refine ⟨hn,?_,?_,?_,h₃,h₅,?_⟩
    · simpa only [centerFace,map_zero,add_zero,subst_id,Nat.cast_mul,Nat.cast_ofNat,
        Nat.cast_one,show (3:ℤ)*10=30 from rfl,show (5:ℤ)*10=50 from rfl]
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
    change Face 3 5 5 4 5 (focus 1 1 (3*5) (MvPolynomial.C a*reindex (mixed 6 1)
      (↑(3*10:ℕ)) 1 P)) (focus 1 1 (5*5) (MvPolynomial.C b*reindex (mixed 6 1)
        (↑(5*10:ℕ)) 1 Q)) _ _
    rw [h₄,h₆]
    exact hf
  exact ⟨U,V,t,J,hg,
    (Cover.level (γ := 7) (B := 10) rfl rfl s.degrees.left s.first.bound).C_mul a,
    (Cover.level (γ := 7) (B := 10) rfl rfl s.degrees.right s.second.bound).C_mul b⟩

end J2.FiveGap
