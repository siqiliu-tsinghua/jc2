module

public import J2.TwentyOne.Cycles
public import J2.TwentyOne.Check
public import J2.TwentyOne.Moment
public import J2.Path.SingleOrbit
public import J2.Residue.Descend
public import J2.Path.Witness
public import J2.Cover.Full

/-! # The twenty-onefold crossing at degree 270 -/

@[expose] public section
noncomputable section
namespace J2.TwentyOne
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N : ℕ} {w : Weight} {L : ℤ}
variable [CharZero K] [IsAlgClosed K]

theorem option {u v d e j : ℕ} {l : List ℕ}
    (h : (⟨u,v,d,e,j,l⟩ : Choice) ∈ live 2 3 18 2 21 0 1 21) :
    u = 2 ∧ v = 3 ∧ d = 12 ∧ e = 4 ∧ j = 0 ∧ l = [5,2] := by
  rwa [TwentyOne.choices,List.mem_singleton,Choice.mk.injEq] at h

theorem opening (h : Chart P Q 2 3 18 2 21) :
    ∃ H L, Tie P Q 2 3 21 2 3 ∧ Cut 2 3 18 2 21 2 3 12 4 ∧ Split P Q H 2 3 21 2 3 ∧
      Orbits (GD.unitLeading (col H)) L 3 0 ∧ Opposite.masses L = [5,2] := by
  obtain ⟨U,V,a,b,d,e,path,g,t,c,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g g.parent_index (grid_one _) (grid_one _) t c hlt s hm
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ := option hL
  rw [h₀] at ho
  obtain ⟨rfl,rfl⟩ := path.trivial h (by decide)
  exact ⟨H,L,t,c,s,ho,hl⟩

omit [CharZero K] [IsAlgClosed K] in
theorem zoom_value (t : Tie P Q 2 3 21 2 3) (hv : Value P (y K*Q) 42 256 20 0) :
    AtIndex (focus 2 3 42 P) (y K*focus 2 3 63 Q) 42 160 14 0 := by
  have hh : zoom 2 3 Q = x K^(2*63)*focus 2 3 63 Q := by
    have hq : Bound (inward 2 3) Q (-((↑(2:ℕ):ℤ)*↑(63:ℕ))) := t.second
    rw [focus,← Nat.cast_mul]
    rw [← Nat.cast_mul] at hq
    exact zoom_eq hq
  refine hv.zoom_to (by decide) t.ap t.bp t.first (n := 2+2*63) ?_ rfl (by decide)
  rw [map_mul,hh,show zoom 2 3 (y K) = x K^2*y K from subst_y _ _,pow_add]
  exact mul_mul_mul_comm _ _ _ _

omit [CharZero K] [IsAlgClosed K] in
theorem char₁ (t : Tie P Q 2 3 21 2 3) : Cover.Character 1 3 0 (focus 2 3 42 P) :=
  Bound.focus_character (m := 2*21) (a := 2) (b := 3) t.first t.bp (by decide) (by decide)

omit [CharZero K] [IsAlgClosed K] in
theorem char₂ (t : Tie P Q 2 3 21 2 3) : Cover.Character 1 3 0 (focus 2 3 63 Q) :=
  Bound.focus_character (m := 3*21) (a := 2) (b := 3) t.second t.bp (by decide) (by decide)

omit [IsAlgClosed K] in
theorem chart_child (h : Chart P Q 2 3 18 2 21)
    (t : Tie P Q 2 3 21 2 3) (c : Cut 2 3 18 2 21 2 3 12 4)
    (s : Split P Q H 2 3 21 2 3)
    (z : K) (hz : (GD.unitLeading (col H)).rootMultiplicity z = 5) :
    Chart (center z (focus 2 3 (2*21) P)) (center z (focus 2 3 (3*21) Q)) 2 3 12 4 5 := by
  rw [GD.unit_order (s.col_ne t.bp)] at hz
  unfold center focus
  have hh := h.child t c s z hz (by decide)
  unfold centerFace at hh
  exact hh

omit [IsAlgClosed K] in
theorem next_source (h : Chart P Q 2 3 18 2 21)
    (t : Tie P Q 2 3 21 2 3) (c : Cut 2 3 18 2 21 2 3 12 4) :
    Source (focus 2 3 (2*21) P) (focus 2 3 (3*21) Q) 24 36 4 := by
  have hj := h.focus_source t c
  norm_num only [Nat.cast_ofNat,show 2*12 = 24 by rfl,show 3*12 = 36 by rfl] at hj
  exact hj

theorem nonzero (h : Chart P Q 2 3 18 2 21) (hv : Value P (y K*Q) 42 256 20 0) :
    False := by
  obtain ⟨H,L,t,c,s,ho,hl⟩ := opening h
  obtain ⟨hm,hd,⟨α,ha,hp⟩,_⟩ := s.normalized t
  exact cycles (P := focus 2 3 (2*21) P) (Q := focus 2 3 (3*21) Q)
    (f := GD.unitLeading (col H)) (a := α) (L := L) hm hd ho hl ha hp
    (char₁ t) (char₂ t) (next_source h t c) (chart_child h t c s) (zoom_value t hv)

theorem seventh (g : Routed P Q H z 2 3 63 27 63 27 3 1 18 2 21 ⟨63,9,[]⟩) :
    False := by
  obtain ⟨U,V,R,J,h,_,_⟩ := Cover.full g.toBranch (γ := 4) rfl rfl
  obtain ⟨hz,_⟩ := g.toBranch.single_orbit (l := 9) (by decide) (by decide +kernel)
  have ht := h.translate (z^3)
  have hh : Column _ _ _ _ := ⟨ht.toFace,by
    rw [order_comp h.monic.ne_zero (by rw [map_add,derivative_C]; simp),
      eval_add,eval_X,eval_C,zero_add,hz]⟩
  obtain ⟨A,B,hc,ha⟩ := hh.lower ht.table.first
  exact nonzero (hc.at_zero hc.mark (by decide)) (hc.zero ha)

end J2.TwentyOne
