module

public import J2.ThreeHundred.SevenGap
public import J2.MomentOrder.Single
public import J2.Path.SideSeries
public import J2.Path.Column
public import J2.Path.SideOrbits

/-! # Two triple roots on the intermediate edge above a tenfold crossing -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixty
open Polynomial Residue Poles
open scoped Classical

open SevenGap
variable {K : Type*} [Field K] {P Q L H : Plane K} {z v : K} {i j : ℕ}

private structure Outer (U V : Plane K) : Prop where
  source : Source V U 90 54 3
  first : Level (dir 1 5) U 54
  second : Level (dir 1 5) V 90
  degree : (border V).natDegree = 90
  root : (border V).rootMultiplicity 0 = 60
  light : ∀ t : K, t ≠ 0 → (border V).rootMultiplicity t ≤ 15
  left : Bound (inward 1 1) U (-36)
  right : Bound (inward 1 1) V (-60)

variable [CharZero K]

private theorem outer_input (g : Branch P Q H z 72 3 5 30 12 3 1 6 2 10)
    (s : PositiveSide P Q L 3 5 72 54 18 30 12 4 1 6 18 3)
    (hl : ∀ t : K, t ≠ 0 → (col L).rootMultiplicity t ≤ 3) :
    ∃ U V J, Outer U V ∧ Poles.Face 3 5 6 2 12
      (innerP 1 U) (innerQ 1 V) (GD.unitLeading (col H)) J := by
  obtain ⟨a,b,J,ha,hb,hf⟩ := Cover.face_coordinates g
  have hU := s.first.bound
  have hV := s.second.bound
  rw [Nat.cast_one] at hU hV
  obtain ⟨h₃,h₄⟩ := hU.parent_gap a (m := 36) (d := 1) g.leading_left.bound rfl rfl
  obtain ⟨h₅,h₆⟩ := hV.parent_gap b (m := 60) (d := 1) g.leading_right.bound rfl rfl
  obtain ⟨_,β,_,hβ,_,hq⟩ := s.powers
  rw [Nat.cast_one] at hq
  obtain ⟨hn,hd,ho⟩ := hV.column_base s.col_ne s.col_degree s.col_zero hβ hq
  unfold columnAt at hn hd ho
  have hn' := mul_ne_zero (C_ne_zero.mpr hb) hn
  refine ⟨_,_,J,⟨?_,?_,?_,?_,?_,?_,h₃,h₅⟩,?_⟩
  · obtain ⟨q,_,hj⟩ := s.minimal.keller
    apply Source.swap
    refine ⟨a*b*(-(1:ℤ)*q),?_⟩
    rw [localJac_scale,column_source hU hV hj,← mul_assoc,← map_mul]
    norm_num
  · exact (Cover.level (γ := 5) (B := 18) rfl rfl s.degrees.left s.first.bound).C_mul a
  · exact (Cover.level (γ := 5) (B := 18) rfl rfl s.degrees.right s.second.bound).C_mul b
  · rw [map_mul,border_C,natDegree_C_mul hb,hd]
  · rw [map_mul,border_C,rootMultiplicity_mul hn',rootMultiplicity_C,zero_add,ho]
  · intro t ht
    rw [map_mul,border_C,rootMultiplicity_mul hn',rootMultiplicity_C,zero_add]
    have he := (hV.column_base s.col_ne s.col_degree (z := t) rfl hβ hq).2.2
    exact he.trans_le (Nat.mul_le_mul_left 5 (hl _ ht))
  unfold innerP innerQ Cluster.focus
  rw [h₄,h₆]
  exact hf

variable [IsAlgClosed K]

private theorem Outer.read (h : Outer P Q) (hi : i ≤ 21)
    (hv : AtIndex Q (y K^j*P^2) 90 400 i v) : Value Q (y K^j*P^2) 60 400 i v := by
  obtain ⟨B,R,hr,rfl⟩ := hv
  have hs : PowerSource Q (y K^j*P^2) 90 108 3 :=
    ⟨P,54,2,dvd_mul_left _ _,rfl,h.source⟩
  have hx := MomentOrder.at_heavy (i := i) (N := 400) (v := entry R i 89)
    (r := 1) (m := 90) (a := (border Q).leadingCoeff) (k := 60) (l := 15) (f := GD.unitLeading (border Q)) ⟨B,R,hr,rfl⟩ hs
  have hn : border Q ≠ 0 := by
    intro he
    have := h.degree
    rw [he,natDegree_zero] at this
    omega
  refine hx (leadingCoeff_ne_zero.mpr hn) ?_ (GD.unit_monic hn)
    ((GD.unit_degree hn).trans h.degree) (by decide) (by decide)
    ((GD.unit_order hn 0).trans h.root) (by decide)
    (fun t ht => by rw [GD.unit_order hn]; exact h.light _ ht)
    (by decide) (by omega) (by omega)
  rw [pow_one,GD.unitLeading,mul_comm (border Q),← mul_assoc,← map_mul,mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hn),
    map_one,one_mul]

omit [CharZero K] [IsAlgClosed K] in
private theorem Outer.expand (h : Outer P Q) (j : ℕ) :
    zoom 1 1 (y K^j*P^2) = x K^(j+72)*(y K^j*innerP 1 P^2) := by
  have hx : zoom 1 1 P = x K^36*innerP 1 P := zoom_eq (m := 36) h.left
  have hy : zoom 1 1 (y K) = x K*y K := by simp [zoom]
  rw [map_mul,map_pow,map_pow,hx,hy,mul_pow,mul_pow,← pow_mul,pow_add,mul_mul_mul_comm]

private theorem Outer.lift (h : Outer P Q) (hj : j ≤ 1) (hi : i ≤ 7)
    (hv : AtIndex Q (y K^j*P^2) 90 400 (i+13+j) v) :
    AtIndex (innerQ 1 Q) (y K^j*innerP 1 P^2) 60 100 i v :=
  (h.read (by omega) hv).zoom_to (m := 60) (by decide) (by decide : 0 < 1)
    (by decide : 0 < 1) h.right (h.expand j) (by omega) (by omega)

private theorem Outer.transfer (h : Outer P Q)
    (h₀ : ∀ i ≤ 6, ∀ v, AtIndex (innerQ 1 Q) (innerP 1 P^2) 60 100 i v → v = 0)
    (hj : j ≤ 1) : AtIndex (innerQ 1 Q) (y K^j*innerP 1 P^2) 60 100 7 0 := by
  apply h.lift hj (by decide)
  have ht : AtIndex Q (vertical (X^j)*P^2) 90 400 (7+13+j) 0 := by
    refine MomentOrder.power_top h.source (by decide) h.second h.first h.degree
      (by decide) (by decide) (E' := 360) (F' := 216) rfl rfl (by decide)
      (natDegree_X_pow _) (monic_X_pow _) (by omega) ?_
    intro q hq i hi
    obtain rfl : q = 0 := by omega
    refine ⟨1,monic_one,natDegree_one,fun v hv => ?_⟩
    have hx : AtIndex Q (y K^0*P^2) 90 400 i v := by simpa using hv
    by_contra hn
    have hh := (h.read (by omega) hx).zoom_min hn (by decide) (by decide : 0 < 1)
      (by decide : 0 < 1) h.right ⟨_,h.expand 0⟩ (by decide)
    have he : i = i-13+13+0 := by omega
    have hu := h.lift (j := 0) (i := i-13) (by decide) (by omega)
      (by rw [← he]; exact hx : AtIndex Q (y K^0*P^2) 90 400 (i-13+13+0) v)
    exact hn (h₀ (i-13) (by omega) v (by simpa using hu))
  rwa [map_pow,vertical_X] at ht

theorem sideTen (g : Routed P Q H z 3 5 54 18 30 12 3 1 6 2 10 ⟨54,6,[(⟨54,18,4,1,6⟩,[3, 3])]⟩) : False := by
  obtain ⟨_,_,hs⟩ := g.legs
  obtain ⟨L,l,F,s,ho,hl⟩ := hs.head.orbits
  have hh : 18 = 12+1*l := s.rise
  obtain rfl : l = 6 := by omega
  change PositiveSide P Q L 3 5 72 54 18 30 12 4 1 6 18 3 at s
  have hw (x : K) (hx : x ≠ 0) : (col L).rootMultiplicity x ≤ 3 := by
    rw [← GD.unit_order s.col_ne,ho.order hx]
    by_contra! hn
    change 3 < F.rootMultiplicity (x^1) at hn
    have hmem := (Opposite.masses_mem F).mpr ⟨_,(GD.root_mem ho.ne).mpr
      (by omega : 0 < F.rootMultiplicity (x^1)),rfl⟩
    rw [hl] at hmem
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hmem
    omega
  obtain ⟨U,V,J,h,hf⟩ := outer_input g.toBranch s hw
  obtain ⟨T,_,ho,hz,hm⟩ := g.forward
  rw [show (Sieve.Edge.mk 30 12 3 1 6 2 10).corners 3 5 = [(0,[10])] by decide +kernel,
    List.mem_singleton,Prod.mk.injEq] at hm
  have hd : T.natDegree = 10 := by rw [← Opposite.masses_total,hm.2]; rfl
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 = 2 := by
    rw [GD.unit_order g.col_ne,g.toBranch.column_mass ho,hd]
  have ha := pow_ne_zero 3 g.root_ne
  have h₁ : (GD.unitLeading (col H)).rootMultiplicity (z^3) = 10 := by
    rw [GD.unit_order g.col_ne,g.toBranch.orbit_order ho ha,pow_one,hz]
  rw [two_roots hf.monic ha hf.degree h₀ h₁] at hf
  apply SevenGap.ten hf ha
  intro he j hj
  exact h.transfer he hj

end J2.ThreeSixty
