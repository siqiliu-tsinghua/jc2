module

public import J2.PowerTrace.Side
public import J2.Path.SideOrbits
public import J2.UnitGap.Input
public import J2.CommonRow.Twenty

/-! # Passing the common index through a side of slope five -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixty
open Polynomial Residue Poles
open scoped Classical

open CommonRow Cluster
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]}
variable {a b : K} {k r s D c m : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem raw_chart (h : Face r s D c m (MvPolynomial.C a*P) (MvPolynomial.C b*Q) f J)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hz : f.rootMultiplicity z = k) (hk : D < c*k) :
    Chart (center z P) (center z Q) r s D c k := by
  have hu := UnitGap.scale (h.chart hz hk) (inv_ne_zero ha) (inv_ne_zero hb)
  simp only [center,map_mul,subst_C] at hu
  simpa only [center,← mul_assoc,← map_mul,inv_mul_cancel₀ ha,
    inv_mul_cancel₀ hb,map_one,one_mul] using hu

private theorem order (h : Chart (center z P) (center z Q) 2 3 12 2 20)
    (hz : f.rootMultiplicity z = 20) {i : ℕ} (hi : Index 2 3 12 58 P Q f i) : i = 51 := by
  obtain ⟨V,L,t,c,s,ho,hl⟩ := TwoFiftyTwo.Twenty.resolve h
  obtain ⟨w,_,hw⟩ := Cluster.realize (s.col_ne t.bp) ho
    (show 7 ∈ Opposite.masses L by simp [hl])
  have he := hi.exact_of_split hz .refl h t c s (w := w) (by rw [hw]; decide)
    (by rw [hw]; decide) (by rw [hw]; decide)
  omega

theorem twenty (g : Routed P Q H z 2 3 90 30 60 24 3 1 12 2 20 ⟨90,30,[(⟨90,30,5,1,30⟩,[6])]⟩) : False := by
  obtain ⟨_,_,hs⟩ := g.legs
  obtain ⟨L,l,F,s,ho,hl⟩ := hs.head.orbits
  have hh : 30 = 24+1*l := s.rise
  obtain rfl : l = 6 := by omega
  change PositiveSide P Q L 2 3 120 90 30 60 24 5 1 6 60 4 at s
  obtain ⟨α,β,R,J,ha,hb,hf⟩ := s.full_coordinates (γ := 6) rfl rfl (by decide)
  obtain ⟨p,q,J',hp,hq,hg⟩ := Cover.face_coordinates g.toBranch
  have hu : Bound (mixed 5 1) P ↑(2*60:ℕ) := s.first.bound
  have hv : Bound (mixed 5 1) Q ↑(3*60:ℕ) := s.second.bound
  obtain ⟨hU,hU'⟩ := hu.cover_gap α (v := 1) (w := 3) (d := 2) (F := 24) (m := 48)
    g.leading_left.bound rfl rfl
  obtain ⟨hV,hV'⟩ := hv.cover_gap β (v := 1) (w := 3) (d := 2) (F := 36) (m := 72)
    g.leading_right.bound rfl rfl
  let A := MvPolynomial.C α*reindex (mixed 5 1) 120 1 P
  let B := MvPolynomial.C β*reindex (mixed 5 1) 180 1 Q
  have hg' : Face 2 3 12 2 24 (MvPolynomial.C (p/α)*focus 2 1 48 A)
      (MvPolynomial.C (q/β)*focus 2 1 72 B)
      (GD.unitLeading (col H)) J' := by
    unfold focus A B
    erw [hU',hV']
    rw [← mul_assoc,← mul_assoc,← map_mul,← map_mul,div_mul_cancel₀ _ ha,
      div_mul_cancel₀ _ hb]
    exact hg
  have hz := (GD.unit_order g.col_ne (z^3)).trans g.col_order
  have h₀ := ho.order_zero
  obtain ⟨i,hi⟩ := index hf.toFace (z := 0) (by rw [h₀]; decide) (by rw [h₀]; decide)
  have ht := hg'.raw_column (div_ne_zero hp ha) (div_ne_zero hq hb) (by decide)
    (z := z^3) (by rw [hz]; decide) (by rw [hz]; decide)
  have hc : center (0:K) = AlgHom.id K (Plane K) := by ext j; fin_cases j <;> simp [center]
  obtain ⟨hi',j,he,hj⟩ := hi.descend (a := 2) (b := 1) (c := 4) h₀ (by rw [hc]; exact .refl)
    (by decide) rfl (by decide) hU hV ht hg'.degree
  have ht' := raw_chart hg' (div_ne_zero hp ha) (div_ne_zero hq hb) hz (by decide)
  rw [order ht' hz hj] at he
  obtain ⟨w,_,hw⟩ := Cluster.realize s.col_ne ho (show 6 ∈ Opposite.masses F by simp [hl])
  have hd := hi.dvd hi' w
  rw [GD.unit_order s.col_ne,hw] at hd
  omega

end J2.ThreeSixty
