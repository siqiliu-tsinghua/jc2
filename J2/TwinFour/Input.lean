module

public import J2.CommonRow.Compatible
public import J2.Path.SideSeries
public import J2.Path.SideOrbits
public import J2.Primitive.Column
public import J2.Local.Descent

/-! # Index 76 on the two ninefold positions and reduction to the ordinary diagonal -/

@[expose] public section
noncomputable section
namespace J2.TwinFour
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] {P Q H T U V W R A B L M N : Plane K}
    {z w α β a b s t u v c d e l p q r J : K} {f g h F G D : K[X]} {i j k m n : ℕ}

structure Mothers (P Q : Plane K) (f : K[X]) (J w : K) : Prop extends
    Face 2 3 18 5 18 P Q f J where
  wn : w ≠ 0
  zero : f.rootMultiplicity 0 = 9
  other : f.rootMultiplicity w = 9
  idx : Index 2 3 18 85 P Q f 76
  left_bound : Bound ordinary P 36
  right_bound : Bound ordinary Q 54

theorem shift (hi : Index 2 3 18 85 P Q f 76) (hn : 0 < i) (t : K) :
    Index 2 3 18 85 (subst (x K) (shiftY i t) P) (subst (x K) (shiftY i t) Q) f 76 := by
  obtain ⟨F,g,e,h,hl⟩ := hi.witness
  obtain ⟨R,hr,hb⟩ := h.eq
  refine ⟨hi.pos,hi.bound,hi.primitive,F,g,e,⟨h.ne,subst (x K) (shiftY i t) R,?_,?_⟩,hl⟩
  · rw [e.move,hr,map_mul,map_pow,subst_x]
  rw [border_shear _ hn,hb]

variable [CharZero K] [IsAlgClosed K]

theorem lower (h : Face 2 3 18 5 18 P Q f J) (hw : w ≠ 0)
    (h₁ : f.rootMultiplicity 0 = 9) (h₂ : f.rootMultiplicity w = 9)
    (hi : Index 2 3 18 85 P Q f 76) (hd : Level (dir 1 7) P 36) :
    ∃ U V, Mothers U V f J w := by
  have ha : AxisData 36 54 5 85 P Q (f^2) (f^3) J := by
    refine ⟨h.first,h.second,pow_ne_zero _ h.monic.ne_zero,pow_ne_zero _ h.monic.ne_zero,
      by decide,by rw [natDegree_pow,h.degree],?_,by decide,by decide,by intro i _ _; omega,
      h.jn,h.equation⟩
    exact not_full_of_order (pow_ne_zero _ h.monic.ne_zero) (z := 0)
      (by rw [order_pow h.monic.ne_zero,h₁]; decide)
      (by rw [order_pow h.monic.ne_zero,h₁,natDegree_pow,h.degree]; decide)
  obtain ⟨U,V,u,i,hp,hq⟩ := ha.lower_keep (l := 7)
    (R := fun U V => Index 2 3 18 85 U V f 76) (by decide) hd hi
    (by intro P Q i t h h' _; exact shift h' (by omega) t)
  have hv : Face 2 3 18 5 18 U V f J :=
    ⟨h.left,h.right,h.coprime,h.dp,h.bound,h.monic,h.degree,h.clock,u.first,u.second,u.jn,u.equation⟩
  exact ⟨_,_,hv,hw,h₁,h₂,i,hp,hq⟩

theorem input (r : Routed P Q H z 2 3 90 18 36 9 9 2 9 7 4
    ⟨90,18,[(⟨90,18,6,1,18⟩,[9])]⟩) :
    ∃ (U V : Plane K) (f : K[X]) (J w : K), Mothers U V f J w := by
  obtain ⟨_,_,hp⟩ := r.legs
  obtain ⟨T,m,L,s,ho,hl⟩ := hp.head.orbits
  obtain ⟨a,b,J,ha,hb,h⟩ := s.coordinates
  have hz : (GD.unitLeading (col T)).rootMultiplicity 0 = 9 := ho.order_zero
  obtain ⟨w,hw,hw'⟩ := Cluster.realize s.col_ne ho (show 9 ∈ Opposite.masses L by simp [hl])
  obtain ⟨i,hi⟩ := CommonRow.index h (z := 0) (by rw [hz]; decide) (by rw [hz]; decide)
  have hu : Bound (mixed 6 1) P ↑(2*18:ℕ) := s.first.bound
  have hv : Bound (mixed 6 1) Q ↑(3*18:ℕ) := s.second.bound
  obtain ⟨hp',h₁⟩ := hu.parent_gap (u := 6) a (d := 3) (m := 18)
    r.toBranch.leading_left.bound (by decide) (by decide)
  obtain ⟨hq',h₂⟩ := hv.parent_gap (u := 6) b (d := 3) (m := 27)
    r.toBranch.leading_right.bound (by decide) (by decide)
  obtain ⟨hpos,hlt⟩ := Cover.positive_zero r.toBranch
  rw [GD.unit_order r.toBranch.col_ne] at hpos hlt
  have hc : Column 2 3 9 38 (MvPolynomial.C a*reindex (mixed ↑(9:ℕ) ↑(2:ℕ)) ↑(2*9:ℕ) 1 P)
      (MvPolynomial.C b*reindex (mixed ↑(9:ℕ) ↑(2:ℕ)) ↑(3*9:ℕ) 1 Q) (col H) := by
    obtain ⟨u,v,hu',hv',hs,ht⟩ := r.toBranch.powers
    obtain ⟨j,hj,he⟩ := r.toBranch.minimal.keller
    refine ⟨by decide,by decide,by decide,r.toBranch.col_ne,
      ⟨0,hpos,by rw [r.toBranch.col_degree]; omega⟩,
      ⟨a*u,mul_ne_zero ha hu',?_⟩,⟨b*v,mul_ne_zero hb hv',?_⟩,
      a*b*(-((2:ℤ):K)*j),mul_ne_zero (mul_ne_zero ha hb)
        (mul_ne_zero (by norm_num) hj),?_⟩
    · rw [map_mul,border_C,r.toBranch.leading_left.bound.border_reindex,hs]
      change _ * col _ = _
      rw [map_mul,col_C,map_pow,← mul_assoc,← map_mul]
    · rw [map_mul,border_C,r.toBranch.leading_right.bound.border_reindex,ht]
      change _ * col _ = _
      rw [map_mul,col_C,map_pow,← mul_assoc,← map_mul]
    rw [localJac_scale,column_source r.toBranch.leading_left.bound r.toBranch.leading_right.bound he,
      ← mul_assoc,← map_mul]
    rfl
  rw [← h₁,← h₂] at hc
  have h₀ : center (0:K) = AlgHom.id K (Plane K) := by ext j; fin_cases j <;> simp [center]
  obtain ⟨_,j,he,hj⟩ := hi.descend (a := 3) (b := 2) (c := 5) hz
    (by rw [h₀]; exact .refl) (by decide) (by decide) (by decide) hp' hq' hc r.toBranch.col_degree
  have hj' := hj.last (z := 0) (by rw [show (col H).rootMultiplicity 0 = 1 by omega]; decide)
  change i*9 = 18*j at he
  have hi' : i = 76 := by omega
  subst i
  obtain ⟨U,V,hU⟩ := lower h hw hz ((GD.unit_order s.col_ne w).trans hw') hi
    ((hu.column_at (u := 6) (γ := 7) (n := 36) s.degrees.left rfl rfl).C_mul a)
  exact ⟨_,_,_,_,_,hU⟩

end J2.TwinFour
