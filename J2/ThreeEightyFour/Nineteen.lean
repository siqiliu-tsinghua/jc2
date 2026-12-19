module

public import J2.ThreeEightyFour.Table
public import J2.ThreeEightyFour.SideRead
import J2.CommonRow.Crossing
import J2.Poles.SideFace
import J2.Path.SideOrders
public import J2.Path.Column
import J2.RationalMinors.Crossing

/-! # An intermediate side with a second principal determinant one order too late -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour
open Polynomial Residue Poles Minors

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q B U V H T R : Plane K} {M L : ℕ → K[X]} {f g : K[X]}
    {a b α β J D z : K} {j i : ℕ}

namespace SideMinor

abbrev Route (P Q H : Plane K) (z : K) :=
  Routed P Q H z 2 3 96 32 76 28 3 1 8 2 23 ⟨96,16,[(⟨96,32,5,1,16⟩,[4])]⟩

abbrev Side (P Q T : Plane K) :=
  PositiveSide P Q T 2 3 128 96 32 76 28 5 1 4 64 4

theorem start (g : Route P Q H z) (s : Side P Q T) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : Face 2 3 64 4 32 (MvPolynomial.C a*columnAt 5 128 P)
      (MvPolynomial.C b*columnAt 5 192 Q) (GD.unitLeading (col T)) J)
    (t : Minors.Table (MvPolynomial.C a*columnAt 5 128 P)
      (MvPolynomial.C b*columnAt 5 192 Q) B 64 600 1 M)
    (hB : border B = border (MvPolynomial.C a*columnAt 5 128 P)) :
    X^137 ∣ (principal M 2).det ∧ (principal M 2).det.coeff 137 ≠ 0 := by
  obtain ⟨u,v,D,hu,hv,hf⟩ := Cover.face_coordinates g.toBranch
  obtain ⟨hp,he⟩ := CommonRow.adjacent (r := 2) (D := 64) (d := 8) (B := 28)
    (u := 3) (v := 5) (a := 2) s.first.bound g.leading_left.bound rfl rfl a
  obtain ⟨hq,he'⟩ := CommonRow.adjacent (r := 3) (D := 64) (d := 8) (B := 28)
    (u := 3) (v := 5) (a := 2) s.second.bound g.leading_right.bound rfl rfl b
  have ho := TwentyThree.marked g.toBranch (.inl rfl) TwentyThree.small_light hf
  refine first h ?_ ?_ t hB hp hq ?_ ?_ (div_ne_zero hu ha) (div_ne_zero hv hb) hf ho
  · rw [GD.unit_order s.col_ne,s.col_zero]
  · intro x hx
    rw [GD.unit_order s.col_ne]
    exact s.col_order_le hx
  · rw [he,← mul_assoc,← map_mul,div_mul_cancel₀ _ ha]
    rfl
  · rw [he',← mul_assoc,← map_mul,div_mul_cancel₀ _ hb]
    rfl

theorem impossible (g : Route P Q H z) (s : Side P Q T) : False := by
  obtain ⟨a,b,J,ha,hb,h⟩ := s.coordinates
  obtain ⟨R,ht⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨hn,hd,ho⟩ := ht.top_orders
  have hw : J2.mixed 5 1 = dir (-1) 5 := by funext i; fin_cases i <;> simp
  have hp : Bound (dir (-1) 5) (MvPolynomial.C a*P) 128 := by rw [← hw]; exact s.first.bound.C_mul a
  have hq : Bound (dir (-1) 5) (MvPolynomial.C b*Q) 192 := by rw [← hw]; exact s.second.bound.C_mul b
  have hy : Bound (axis 1) (MvPolynomial.C a*P) 64 := (ht.minimal.horizontal ht.left).bound.C_mul a
  have hF : Face 2 3 64 4 32 (reindex (dir (-1) 5) 128 1 (MvPolynomial.C a*P))
      (reindex (dir (-1) 5) 192 1 (MvPolynomial.C b*Q)) (GD.unitLeading (col T)) J := by
    rw [reindex_C_mul,reindex_C_mul,← hw]
    exact h
  have hu : (slice (reindex (dir (-1) 5) 128 1 (MvPolynomial.C a*P)) 64).eval 0 = 1 := by
    rw [slice_border,hF.first,← show ((GD.unitLeading (col T))^2).natDegree = 64 by
      rw [natDegree_pow,hF.degree],coeff_natDegree]
    exact (hF.monic.pow _).leadingCoeff
  obtain ⟨B,L,t,hB⟩ := RationalMinors.local_table (reindex_y _ hy) (by decide) hu
    (reindex (dir (-1) 5) 192 1 (MvPolynomial.C b*Q)) (by decide : 0 < 600) 1
  have hK : Keller (MvPolynomial.C a*P) (MvPolynomial.C b*Q) := by
    obtain ⟨e,hne,hj⟩ := g.minimal.keller
    exact ⟨a*(b*e),mul_ne_zero ha (mul_ne_zero hb hne),
      by rw [jac_C_mul_left,jac_C_mul_right,hj,map_mul,map_mul]⟩
  have hord (x : K) : (slice (MvPolynomial.C a*P) 64).rootMultiplicity x =
      2*(row R).rootMultiplicity x := by
    rw [slice_scale,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha) hn),
      rootMultiplicity_C,zero_add]
    exact ho x
  have hz : (row R).rootMultiplicity 0 = 96 := ht.order_zero g.centered
  have hc : RationalMinors.Cap 64 192 5 64 600 1 L := by
    refine RationalMinors.side_cap (k := 3) hK hy (by decide) hp hq hu ?_ ?_ (by decide)
      (b := 256) ((total_bound g.degrees.left).C_mul a) (by decide) ?_ ?_ (by decide) t hB
    · rw [slice_scale]; exact mul_ne_zero (C_ne_zero.mpr ha) hn
    · rw [slice_scale,natDegree_mul (C_ne_zero.mpr ha) hn,natDegree_C,zero_add]
      exact hd
    · intro x hx
      rw [hord]
      have hh := Cover.two_orders ht.ne hx
      rw [ht.degree,hz] at hh
      change (row R).rootMultiplicity x + 96 ≤ 96 at hh
      have hx' : (row R).rootMultiplicity x = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_right (show (row R).rootMultiplicity x + 96 ≤ 0 + 96 from hh))
      rw [hx']; decide
    rw [hord,hz]
  rw [reindex_C_mul,reindex_C_mul,← hw] at t
  rw [reindex_C_mul,← hw] at hB
  obtain ⟨hl,hne⟩ := start g s ha hb h t hB
  exact hne (hc (n := 11) (by decide) (by decide) (by decide) (by decide) (by decide) hl)

end SideMinor

theorem track19 (g : Routed P Q H z 2 3 96 32 76 28 3 1 8 2 23 ⟨96,16,[(⟨96,32,5,1,16⟩,[4])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 32 = 28+1*l := s.rise
  obtain rfl : l = 4 := by omega
  exact SideMinor.impossible g s

end J2.ThreeEightyFour
