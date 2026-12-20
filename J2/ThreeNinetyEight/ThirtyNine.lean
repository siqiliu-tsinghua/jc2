module

public import J2.ThreeNinetyEight.Table
public import J2.TwoFiftyTwo.Twenty.Split
public import J2.Residue.OffGrid
public import J2.Residue.ChildDelay
public import J2.Poles.SplitMoments
public import J2.MomentOrder.Chart
public import J2.Path.SingleOrbit
import J2.OneFortyFour.Eight
import J2.TwoForty.Triple.Away

/-! # The quadratic weight at a thirty-threefold point -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight
open Polynomial Residue Poles Cluster Opposite GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

namespace ThirtyThree

theorem resolve (g : Chart P Q 2 3 12 1 33) :
    ∃ H L, Tie P Q 2 3 33 1 3 ∧ Cut 2 3 12 1 33 1 3 3 2 ∧
      Split P Q H 2 3 33 1 3 ∧ Orbits (unitLeading (col H)) L 3 0 ∧ masses L = [8,1,1,1] := by
  obtain ⟨U,V,a,b,d,e,path,h,t,u,he|⟨hlt,H,s,hm⟩⟩ := g.resolve
  · exact absurd (h.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  have hn : Parent U 2 12 12 := fun _ _ h _ => h
  obtain ⟨L,ho,hL⟩ := Cluster.split h hn (grid_one _) (grid_one _) t u hlt s hm
  rw [show live 2 3 12 1 12 0 1 33 = [⟨1,3,3,2,0,[8,1,1,1]⟩] by decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hL
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ := hL
  obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
  rw [h₀] at ho
  exact ⟨H,L,t,u,s,ho,hl⟩


open scoped Classical

private theorem exclude (h : Chart P Q 2 3 12 1 33) (t : Tie P Q 2 3 33 1 3)
    (u : Cut 2 3 12 1 33 1 3 3 2) (s : Split P Q H 2 3 33 1 3)
    {L : K[X]} (ho : Orbits (unitLeading (col H)) L 3 0) (hl : masses L = [8,1,1,1])
    (hv : ∀ j < 4, AtIndex (focus 1 3 66 P) (y K^j*focus 1 3 99 Q) 66 30 3 0) : False := by
  have hn := s.col_ne t.bp
  obtain ⟨hm,hd,⟨α,hα,hp⟩,_⟩ := s.normalized t
  have hg (z : K) (hz : (unitLeading (col H)).rootMultiplicity z = 8) :
      Chart (center z (focus 1 3 66 P)) (center z (focus 1 3 99 Q)) 2 3 3 2 8 :=
    h.child t u s z (by rwa [unit_order hn] at hz) (by decide)
  obtain ⟨w,hw,hw'⟩ := split_moments hp hα hm hd (by decide) (by decide) (by decide)
    (by decide) (by decide) hg (by decide +kernel) (a := 1) (b := 3)
    (by decide) rfl rfl (by decide) hv (by
      intro z hz he G v hx
      have h₀ := ho.order_zero
      rw [unit_order hn] at h₀ hz he hx
      have hm := TwoForty.First.member hn (by rwa [h₀]) z hz (L := L) (b := 3)
      rw [h₀,hl] at hm
      simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hm
      rw [show (col H).rootMultiplicity z = 1 by omega] at hx
      obtain ⟨_,_,hw,hb,hr⟩ := hx
      by_contra hc
      exact absurd (hw.power_weight (by decide) hb (by decide : 3+2*(2*3) < 30)
        (hr.trans_ne hc) (((h.focus_source t u).multiple G).centered z) (by decide))
        (by decide))
  obtain ⟨z,_,hz⟩ := Cluster.realize hn ho (show 8 ∈ masses L by simp [hl])
  obtain ⟨A,ha,_⟩ := hw.interpolate ⟨z,(mem_group (by decide)).mpr ((unit_order hn z).trans hz)⟩
    (by
      intro a ha
      have hc := hg a ((mem_group (by decide)).mp ha)
      obtain ⟨J,hJ,hj⟩ := hc.equation
      obtain ⟨B,T,ht,hb,he⟩ := hw' a ha
      exact he.symm.trans_ne (OneFortyFour.strong hc hj hJ ht hb))
  have := MomentOrder.group_bound (unitLeading (col H)) 8
  rw [hd] at this
  omega

private theorem early (h : Chart P Q 2 3 12 1 33) (hi : i ≤ 12)
    (hv : Value P (G*Q) 66 128 i v) : v = 0 := by
  obtain ⟨H,L,t,u,s,ho,hl⟩ := resolve h
  by_contra hn
  rw [← pow_one Q] at hv
  obtain ⟨j,W,hj,hw⟩ := hv.power_child hn (by decide) t.ap t.bp t.second t.first
    (l := 0) (by simp) (M := 30) (by decide)
  rw [pow_one] at hw
  refine hn (h.after_split t u s hw (by omega) ?_)
  intro z m hm he
  subst m
  have hf := s.col_ne t.bp
  have hz := ho.order_zero
  rw [unit_order hf] at hz
  have hd := TwoForty.First.member hf (by rwa [hz]) z hm (L := L) (b := 3)
  rw [hz,hl] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hd
  rcases hd with hd|hd|hd
  · omega
  · rw [hd]
    exact .inr ⟨by decide,1,3,by decide +kernel,by decide,rfl,by omega,by decide⟩
  rw [hd]
  exact .inl ⟨by decide,by omega⟩

private theorem isolate (h : Face 2 3 12 1 48 P Q f J) (hz : f.rootMultiplicity z = 33)
    (hl : ∀ t, t ≠ z → f.rootMultiplicity t ≤ 11)
    (hi : i ≤ 13) (hv : AtIndex P (G*Q) 96 128 i v) :
    Value (center z P) (center z (G*Q)) 66 128 i v := by
  obtain ⟨w,he,hw⟩ := hv.root_sum (c := 1) (r := 2) (m := 48)
    (by rw [map_one,one_mul,h.first]) one_ne_zero h.monic h.degree
    (by decide) (by decide) (by omega)
  rw [Finset.sum_eq_single_of_mem z ((GD.root_mem h.monic.ne_zero).mpr
    (by rw [hz]; decide))] at he
  · have hx := hw z ((rootMultiplicity_pos h.monic.ne_zero).mp (by rw [hz]; decide))
    rw [hz,he] at hx
    exact hx
  intro a ha hn
  have hp := (GD.root_mem h.monic.ne_zero).mp ha
  have hm := hl a hn
  obtain ⟨_,_,ht,hb,hr⟩ := hw a ((rootMultiplicity_pos h.monic.ne_zero).mp hp)
  by_contra hc
  have ht' := ht.power_weight (by omega) hb (by omega : i+2*(2*12) < 128)
    (hr.trans_ne hc) ((h.source.multiple G).centered a) (by omega)
  have h₁ : (↑(2*12:ℕ):ℤ)+i-↑(3*12:ℕ) ≤ 1 := by omega
  have := mul_le_mul_of_nonneg_right h₁ (Int.natCast_nonneg (2*f.rootMultiplicity a))
  omega

private theorem finish (h : Data 2 3 12 1 48 3 P Q R f J) (hz : f.rootMultiplicity z = 33)
    (hl : ∀ t, t ≠ z → f.rootMultiplicity t ≤ 11) : False := by
  have g := h.chart hz (by decide)
  obtain ⟨H,L,t,u,s,ho,hl'⟩ := resolve g
  have hp : Level (dir 1 3) P 96 := h.table.first
  have hq : Level (dir 1 3) Q 144 := h.table.second
  have hd : (border P).natDegree = 96 := by rw [h.first,natDegree_pow,h.degree]
  have hv : AtIndex P (vertical ((X-C z)^2)*Q^1) 96 128 13 0 := by
    refine MomentOrder.power_top h.source (by decide) hp hq hd (by decide) (by decide)
      (E' := 264) (F' := 396) rfl rfl (by decide) (d := 2)
      (by rw [natDegree_pow,natDegree_X_sub_C]) ((monic_X_sub_C z).pow 2) (by decide) ?_
    intro p hp j hj
    refine ⟨X^p,monic_X_pow p,natDegree_X_pow p,fun v hv => ?_⟩
    rw [pow_one] at hv
    have hw := isolate h.toFace hz hl (by omega) hv
    rw [map_mul] at hw
    exact early g (by omega) hw
  have hc : center z (vertical (X-C z)) = y K := by
    rw [map_sub,vertical_X,vertical_C]
    simp [center]
  apply exclude g t u s ho hl'
  intro j hj
  have he : ∃ v, Value (center z P) (y K^j*(center z Q)^1) 66 128 13 v ∧ (j = 2 → v = 0) := by
    obtain ⟨w,hw,hw'⟩ : ∃ w, AtIndex P (vertical ((X-C z)^j)*Q^1) 96 128 13 w ∧
        (j = 2 → w = 0) := by
      by_cases he : j = 2
      · subst j; exact ⟨0,hv,fun _ => rfl⟩
      obtain ⟨B,T,hT,_⟩ := prepared (by rw [h.first]; exact h.monic.pow 2) hd (by decide)
        (by decide : 0 < 128) (vertical ((X-C z)^j)*Q^1)
      exact ⟨_,⟨_,_,hT,rfl⟩,fun hh => (he hh).elim⟩
    rw [pow_one] at hw
    have hx := isolate h.toFace hz hl le_rfl hw
    rw [map_mul,map_pow,map_pow,hc] at hx
    exact ⟨w,by rwa [pow_one],hw'⟩
  obtain ⟨v,hw,he⟩ := he
  rw [← pow_one (focus 1 3 99 (center z Q))]
  by_cases h₂ : j = 2
  · rw [he h₂] at hw
    exact hw.weighted_child (by decide) t.ap t.bp t.first t.second (by omega) (by omega)
  exact hw.off_grid (by decide) t.ap t.bp t.first t.second
    (by interval_cases j <;> first | decide | contradiction) (by omega)

end ThirtyThree

theorem track39 (g : Routed P Q H z 2 3 84 48 84 48 2 1 12 1 33 ⟨84,12,[]⟩) : False := by
  obtain ⟨U,V,W,F,J,h,hw,_,he⟩ := input_column g.toBranch (γ := 3) rfl rfl
  obtain ⟨L,κ,ho,hz⟩ := g.toBranch.positions
  have hc := g.toBranch.corners ho hz
  rw [show (Sieve.Edge.mk 84 48 2 1 12 1 33).corners 2 3 =
    [(0,[33,6,3]),(0,[33,9])] by decide +kernel,
    List.mem_cons,List.mem_singleton,Prod.mk.injEq,Prod.mk.injEq] at hc
  have hl := (g.toBranch.single_orbit (l := 12) (by decide) (by decide +kernel)).2
  refine ThirtyThree.finish h hw ?_
  rw [he]
  change ∀ x, x ≠ z^2 → (unitLeading (col H)).rootMultiplicity x ≤ 11
  intro x hx
  have hu := g.toBranch.column_positions ho
  by_cases h₀ : x = 0
  · subst x
    rw [hu.order_zero,← masses_total]
    rcases hc with ⟨_,he⟩|⟨_,he⟩ <;> rw [he] <;> decide
  have hh := hl x hx
  rw [hu.order h₀] at hh ⊢
  by_contra! ht
  have hm := (masses_mem L).mpr ⟨x^1,(root_mem hu.ne).mpr (by omega),rfl⟩
  rcases hc with ⟨_,he⟩|⟨_,he⟩ <;> simp only [he,List.mem_cons,List.not_mem_nil,or_false] at hm <;> omega

end J2.ThreeNinetyEight
