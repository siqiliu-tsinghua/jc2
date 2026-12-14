module

public import J2.TwoFiftyTwo.LevelTwo.Input
public import J2.Poles.TripleCube
public import J2.Poles.Factors
public import J2.Cluster.Normalized
public import J2.Sixfold.Shift
public import J2.Residue.ConjugatePair
public import J2.Residue.Descend

/-! # The two conjugate triple points at slope nine halves -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.LevelTwo
open Polynomial Poles Residue Cluster Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K}
    {L : Polynomial K} {z : K}

theorem vanish_cube (g : Branch P Q H z 84 2 3 70 14 7 1 28 6 6) :
    ∃ U V : Plane K, Chart U V 2 3 28 6 6 ∧ Value U (V^3) 12 512 199 0 := by
  obtain ⟨U,V,R,J,w,h,hw,_,hs⟩ := input g le_rfl
  obtain ⟨S,ht⟩ := table h.table.monic (by decide) (by decide : 0 < 2) h.table.first
    (n := 126) ((h.table.second.pow 3).mono (by decide))
  have hh : entry S 199 (2*14-1) = 0 := by
    by_contra hn
    have := ht.numerator _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_dir,idx_left,idx_right] at this
    norm_num at this
  have hv := (ht.forward 512).select_power
    (show (border U).rootMultiplicity w = 12 by rw [h.first,order_pow h.monic.ne_zero,hw])
    (by decide) (by decide) (i := 199) (by decide) (h.toFace.source.power 3) (by
      intro t hn _
      have := hs t hn
      rw [h.first,order_pow h.monic.ne_zero]
      norm_num
      omega)
  rw [hh,map_pow] at hv
  exact ⟨_,_,h.chart hw (by decide),hv⟩

theorem six_pair (h : Chart P Q 2 3 28 6 6) (t : Tie P Q 2 3 6 9 2)
    (u : Cut 2 3 28 6 6 9 2 2 3) (s : Split P Q H 2 3 6 9 2)
    (ho : Orbits (GD.unitLeading (col H)) L 2 0) (hl : masses L = [3])
    (hv : Value P (Q^3) 12 512 199 0) : False := by
  obtain ⟨z,hz,hz'⟩ := Cluster.realize (s.col_ne t.bp) ho (show 3 ∈ masses L by simp [hl])
  obtain ⟨hm,hd,⟨α,ha,hp⟩,_⟩ := s.normalized t
  have hw := (GD.unit_order (s.col_ne t.bp) z).trans hz'
  have hw' : (GD.unitLeading (col H)).rootMultiplicity (-z) = 3 := by
    rw [ho.order (neg_ne_zero.mpr hz),neg_sq,← ho.order hz,hw]
  have hf := pair_roots hm hd hw hw' (neg_ne_self.mpr hz).symm
  rw [hf,mul_pow,← pow_mul,← pow_mul] at hp
  have hh := hv.next_power (by decide) t.ap t.bp t.second t.first
    (j := 11) (M := 64) rfl (by decide)
  have hp' := t.first.focus_character_of_dvd (u := 1) (E := 0) t.bp (by decide) (by decide)
  have hq' := t.second.focus_character_of_dvd (u := 1) (E := 0) t.bp (by decide) (by decide)
  have hx := hh.conjugate_zero (m := 6) (by decide) (by decide) ha hz hp hp' (hq'.pow 3)
    (by decide)
  rw [map_pow] at hx
  have hc := h.child t u s z hz' (by decide)
  exact hc.triple_cube (Sixfold.three hc) (d := 1) rfl (by decide) rfl rfl (by decide) hx

theorem six (g : Chart P Q 2 3 28 6 6) (hv : Value P (Q^3) 12 512 199 0) : False := by
  obtain ⟨U,V,a,b,d,e,path,g,t,u,he|⟨ht,H,s,hm⟩⟩ := g.resolve
  · exact absurd (g.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hl⟩ := Cluster.split g g.parent_index (grid_one _) (grid_one _) t u ht s hm
  rw [show live 2 3 28 6 6 0 1 6 = [⟨9,2,2,3,0,[3]⟩] by decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hl
  obtain ⟨rfl,rfl,rfl,rfl,h₀,h₁⟩ := hl
  rw [h₀] at ho
  exact six_pair g t u s ho h₁ (hv.power_shifts (by decide) path)

theorem nineteenth (g : Routed P Q H z 2 3 70 14 70 14 7 1 28 6 6 ⟨70,14,[]⟩) : False := by
  obtain ⟨U,V,h,hv⟩ := vanish_cube g.toBranch
  exact six h hv

end J2.TwoFiftyTwo.LevelTwo
