module

public import J2.ThreeNinetyEight.FortyTwoFork
import J2.DoubleOctuple.Jet
import J2.Poles.JetGap
import J2.Residue.Shifts
import J2.TwoForty.Triple.Away

/-! # Reading the eightfold roots at the second split -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight.FortyTwoFold
open Polynomial Residue Poles Cluster Opposite GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f L : K[X]} {i j k m n : ℕ}

theorem eight (h : Chart P Q 2 3 6 4 8) (hv : Value P Q 16 96 6 0) : False := by
  obtain ⟨U,V,path,h',t⟩ := h.forced (by decide +kernel) (by decide : Nat.Coprime 2 3) rfl
  exact h'.jet_gap t DoubleOctuple.Jet.test (δ := 2) rfl (by decide) rfl (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) (by decide) rfl rfl (by decide)
    (by decide) (by decide) (by decide) rfl (by decide) (hv.shifts (by decide) path)

open scoped Classical

omit [IsAlgClosed K] in
theorem Second.orders (h : Second P Q H L) (z : K) (hz : 0 < (col H).rootMultiplicity z) :
    (col H).rootMultiplicity z = 1 ∨ (col H).rootMultiplicity z = 8 := by
  have hx := TwoForty.First.member (h.split.col_ne h.tie.bp) (by rw [h.zero]; exact h.orbit)
    z hz (L := L) (b := 1)
  rw [h.zero] at hx
  rcases h.mass with h|h <;> simp only [h,List.mem_cons,List.not_mem_nil,or_false,or_self] at hx <;> omega

theorem Second.exclude (h : Second P Q H L)
    (hv : ∀ j < 3, AtIndex (F P) (y K^j*G' Q) 48 96 6 0) : False := by
  have hn := h.split.col_ne h.tie.bp
  obtain ⟨hm,hd,⟨α,hα,hp⟩,_⟩ := h.split.normalized h.tie
  have hg (z : K) (hz : (unitLeading (col H)).rootMultiplicity z = 8) :
      Chart (center z (F P)) (center z (G' Q)) 2 3 6 4 8 :=
    h.chart.child h.tie h.cut h.split z (by rwa [unit_order hn] at hz) (by decide)
  obtain ⟨w,hw,hw'⟩ := split_moments hp hα hm hd (by decide) (by decide) (by decide)
    (by decide) (by decide) hg (by decide +kernel) (a := 2) (b := 3)
    (by decide) rfl rfl (by decide) hv (by
      intro z hz he G v hx
      rw [unit_order hn] at hz he hx
      rw [(h.orders z hz).resolve_right he] at hx
      obtain ⟨_,_,ht,hb,hr⟩ := hx
      by_contra hc
      exact absurd (ht.power_weight (by decide) hb (by decide : 6+2*(2*6) < 96)
        (hr.trans_ne hc) (((h.chart.focus_source h.tie h.cut).multiple G).centered z)
        (by decide)) (by decide))
  obtain ⟨z,_,hz⟩ := Cluster.realize hn h.orbit (show 8 ∈ masses L by rcases h.mass with hl|hl <;> simp [hl])
  obtain ⟨A,ha,_⟩ := hw.interpolate ⟨z,(mem_group (by decide)).mpr ((unit_order hn z).trans hz)⟩
    (by
      intro a ha he
      have hc := hg a ((mem_group (by decide)).mp ha)
      exact eight hc (by rw [← he]; exact hw' a ha))
  have := MomentOrder.group_bound (unitLeading (col H)) 8
  rw [hd] at this
  omega

theorem Second.early (h : Second P Q H L) (hi : i < 31+j)
    (hv : Value P (y K^j*Q) 48 384 i v) (hj : j ≤ 2) : v = 0 := by
  by_contra hn
  have t := h.tie
  rw [← pow_one Q] at hv
  obtain ⟨l,W,hl,hw⟩ := hv.power_child hn (by decide) t.ap t.bp t.second t.first
    (l := 1*j) (by rw [map_pow,zoom,subst_y,mul_pow,← pow_mul]; exact dvd_mul_right _ _)
    (M := 96) (by omega)
  rw [pow_one] at hw
  refine hn (h.chart.after_split t h.cut h.split hw (by omega) ?_)
  intro z m hm he
  subst m
  rcases h.orders z hm with he|he <;> rw [he]
  · exact .inl ⟨by decide,by omega⟩
  exact .inr ⟨by decide,2,3,by decide +kernel,by decide,rfl,by omega,by decide⟩

theorem First.early (h : First P Q H L) (hi : i ≤ 12)
    (hv : Value P (y K^j*Q) 84 128 i v) (hj : j ≤ 2) : v = 0 := by
  by_contra hn
  have t := h.tie
  rw [← pow_one Q] at hv
  obtain ⟨l,W,hl,_⟩ := hv.power_child hn (by decide) t.ap t.bp t.second t.first
    (l := 1*j) (by rw [map_pow,zoom,subst_y,mul_pow,← pow_mul]; exact dvd_mul_right _ _)
    (M := 384) (by omega)
  have hw := hv.weighted_child (by decide) t.ap t.bp t.first t.second
    (j := l) hl (M := 384) (by omega)
  rw [pow_one] at hw
  obtain ⟨_,_,g⟩ := h.inner.second
  exact hn (g.early (i := l) (j := j) (by omega) (h.axis (by omega) hw) hj)

theorem First.exclude (h : First P Q H L)
    (ht : ∀ j < 3, ∃ v, Value P (y K^j*Q) 84 128 13 v ∧ (j = 2 → v = 0)) :
    False := by
  obtain ⟨_,_,g⟩ := h.inner.second
  apply g.exclude
  intro j hj
  obtain ⟨v,hv,he⟩ := ht j hj
  rw [← pow_one Q] at hv
  have hw : AtIndex (A P) (y K^j*(B Q)^1) 84 384 (31+j) 0 := by
    by_cases hd : j = 2
    · rw [he hd] at hv
      exact hv.weighted_child (by decide) h.tie.ap h.tie.bp h.tie.first h.tie.second
        (by omega) (by omega)
    exact hv.off_grid (by decide) h.tie.ap h.tie.bp h.tie.first h.tie.second
      (by rw [Nat.ModEq]; omega) (by omega)
  rw [pow_one] at hw
  have hi := h.axis (by omega) hw
  rw [← pow_one (B Q)] at hi
  rw [← pow_one (G' (B Q))]
  exact hi.weighted_child (by decide) g.tie.ap g.tie.bp g.tie.first g.tie.second
    (by omega) (by omega)

end J2.ThreeNinetyEight.FortyTwoFold
