module

public import J2.ThreeNinetyEight.ThirtyTwoFork
import J2.ThreeNinetyEight.FourJet
import J2.Poles.JetGap
import J2.Residue.Shifts
import J2.TwoForty.Triple.Away

/-! # Reading the six triple roots at the second split -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight.ThirtyTwo
open Polynomial Residue Poles Cluster Opposite GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f L : K[X]} {i j k m n : ℕ}

theorem triple (h : Chart P Q 2 3 14 21 3) (hv : Value P Q 6 96 14 0) : False := by
  obtain ⟨U,V,path,h',t⟩ := h.forced (by decide +kernel) (by decide : Nat.Coprime 7 2) rfl
  exact h'.jet_gap t FourJet.test (δ := 7) rfl (by decide) rfl (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) (by decide) rfl rfl (by decide)
    (by decide) (by decide) (by decide) rfl (by decide) (hv.shifts (by decide) path)

open scoped Classical

omit [IsAlgClosed K] in
theorem Second.orders (h : Second P Q H L) (z : K) (hz : 0 < (col H).rootMultiplicity z) :
    (col H).rootMultiplicity z = 3 := by
  have hx := TwoForty.First.member (h.split.col_ne h.tie.bp) (by rw [h.zero]; exact h.orbit)
    z hz (L := L) (b := 2)
  rw [h.zero,h.mass] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hx
  omega

theorem Second.exclude (h : Second P Q H L)
    (hv : ∀ j < 6, AtIndex (F P) (y K^j*G' Q) 36 96 14 0) : False := by
  have hn := h.split.col_ne h.tie.bp
  obtain ⟨hm,hd,⟨α,hα,hp⟩,_⟩ := h.split.normalized h.tie
  have hg (z : K) (hz : (unitLeading (col H)).rootMultiplicity z = 3) :
      Chart (center z (F P)) (center z (G' Q)) 2 3 14 21 3 :=
    h.chart.child h.tie h.cut h.split z (by rwa [unit_order hn] at hz) (by decide)
  obtain ⟨w,hw,hw'⟩ := split_moments hp hα hm hd (by decide) (by decide) (by decide)
    (by decide) (by decide) hg (by decide +kernel) (a := 7) (b := 2)
    (by decide) rfl rfl (by decide) hv (by
      intro z hz he
      rw [unit_order hn] at hz he
      exact absurd (h.orders z hz) he)
  obtain ⟨z,_,hz⟩ := Cluster.realize hn h.orbit (show 3 ∈ masses L by simp [h.mass])
  obtain ⟨A,ha,_⟩ := hw.interpolate ⟨z,(mem_group (by decide)).mpr ((unit_order hn z).trans hz)⟩
    (by
      intro a ha he
      have hc := hg a ((mem_group (by decide)).mp ha)
      exact triple hc (by rw [← he]; exact hw' a ha))
  have := MomentOrder.group_bound (unitLeading (col H)) 3
  rw [hd] at this
  omega

theorem Second.early (h : Second P Q H L) (hi : 2*i < 109+5*j)
    (hv : Value P (y K^j*Q) 36 384 i v) (hj : j ≤ 6) : v = 0 := by
  by_contra hn
  have t := h.tie
  rw [← pow_one Q] at hv
  obtain ⟨l,W,hl,hw⟩ := hv.power_child hn (by decide) t.ap t.bp t.second t.first
    (l := 5*j) (by rw [map_pow,zoom,subst_y,mul_pow,← pow_mul]; exact dvd_mul_right _ _)
    (M := 96) (by omega)
  rw [pow_one] at hw
  refine hn (h.chart.after_split t h.cut h.split hw (by omega) ?_)
  intro z m hm he
  subst m
  rw [h.orders z hm]
  exact .inr ⟨by decide,7,2,by decide +kernel,by decide,rfl,by omega,by decide⟩

theorem First.early (h : First P Q H L) (hi : 2*i < 25+j)
    (hv : Value P (y K^j*Q) 64 128 i v) (hj : j ≤ 6) : v = 0 := by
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

/-- Even weights miss the required congruence. For odd weights the two
changes of variables read precisely orders 13, 14 and 15. -/
theorem First.exclude (h : First P Q H L)
    (ht : ∀ j < 6, ∃ v, Value P (y K^j*Q) 64 128 ((25+j)/2) v ∧ (2 ∣ j+1 → v = 0)) :
    False := by
  obtain ⟨_,_,g⟩ := h.inner.second
  apply g.exclude
  intro j hj
  obtain ⟨v,hv,he⟩ := ht j hj
  rw [← pow_one Q] at hv
  let l := 7*((25+j)/2)-33-j
  have hl : l+33+j = 7*((25+j)/2) := by unfold l; omega
  have hw := hv.weighted_child (by decide) h.tie.ap h.tie.bp h.tie.first h.tie.second
    (j := l) (by omega) (M := 384) (by omega)
  rw [pow_one] at hw
  have hi := h.axis (by omega) hw
  rw [← pow_one (B Q)] at hi
  rw [← pow_one (G' (B Q))]
  by_cases hd : 2 ∣ j+1
  · rw [he hd] at hi
    exact hi.weighted_child (by decide) g.tie.ap g.tie.bp g.tie.first g.tie.second
      (by omega) (by omega)
  exact hi.off_grid (by decide) g.tie.ap g.tie.bp g.tie.first g.tie.second
    (by rw [Nat.ModEq]; omega) (by omega)

end J2.ThreeNinetyEight.ThirtyTwo
