module

public import J2.Fourteen360.Angle
public import J2.Fourteen360.Moment
public import J2.SevenPairs.Plain

/-! # The square interpolation condition on seven pairs of simple points -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {r k i j m n : ℕ}

open Approx
open SevenPairs (stem Plain Interpolates)

omit [CharZero K] [IsAlgClosed K] in
theorem Focused.mirror_eq (s : Focused 2 P Q a g) : mirror (lower P) = lower P := by
  have hh := s.tie.first.focus_character_of_dvd (E := 0) (u := 1)
    (by decide) (by decide) (by decide) (-1) (by simp)
  simpa [J2.dilate,mirror,lower] using hh

theorem Focused.odd (s : Focused 2 P Q a g) (ht : border T = stem a g)
    (he : lower P-T^2 = x K^3*W) (hd : (border W).natDegree ≤ 7) :
    (border W).comp (-X) = -(border W) := by
  have hv := congrArg mirror he
  rw [map_sub,s.mirror_eq,map_pow,map_mul,map_pow,show mirror (x K) = -x K by
    simp [mirror],show (-x K)^3 = -(x K^3) by ring] at hv
  have hx : T^2-(mirror T)^2 = x K^3*(-mirror W-W) := by
    linear_combination hv-he
  by_contra hn
  have hn' : border (-mirror W-W) ≠ 0 := by
    rw [map_sub,map_neg,mirror_border,sub_ne_zero]
    exact mt neg_eq_iff_eq_neg.mp hn
  have hr : PowerRow 2 (T^2) 3 (border (-mirror W-W)) :=
    ⟨by decide,hn',_,_,hx,rfl⟩
  have h₀ := hr.degree_of_lift (l := 4) (by decide) (by decide) (ht ▸ s.sd)
    (by rw [sub_self]; exact dvd_zero _) (by decide)
  rw [map_sub,map_neg,mirror_border] at h₀
  have h₁ := h₀.trans (natDegree_sub_le _ _)
  rw [natDegree_neg,natDegree_comp,natDegree_neg,natDegree_X,mul_one] at h₁
  omega

theorem Focused.interpolate (s : Focused 2 P Q a g) (h : Input 2 P Q R f J a b) (ho : Plain g) :
    Interpolates g := by
  obtain ⟨T,W,ht,he,hd⟩ := s.reduced h ho
  obtain ⟨E,hE,hW⟩ := SevenPairs.odd_expand (s.odd ht he hd) hd
  obtain ⟨c,hc,hj⟩ := s.equation
  refine ⟨E,(8*c)/(15*a^2),hE,div_ne_zero (mul_ne_zero (by norm_num) hc)
    (mul_ne_zero (by norm_num) (pow_ne_zero _ s.sep)),?_⟩
  intro z hz
  have hu := ho.simple ((rootMultiplicity_pos s.monic.ne_zero).mpr hz)
  have hv := simple (s.child z 1 hu (by decide)) s.first s.second hj ((s.ord z).trans hu) he
  rw [hW,eval_mul,eval_X,expand_eval,stem,derivative_C_mul,eval_mul,eval_C] at hv
  rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero _ s.sep))]
  linear_combination hv

theorem two (h : Routed P Q H z 2 5 56 16 56 16 4 1 8 3 14 ⟨56,8,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,_,_,t⟩ := input h.toBranch
  obtain ⟨g,s,ho⟩ := t.pairs
  obtain ⟨_,hc⟩ := s.clock
  obtain ⟨_,_,hh⟩ := SevenPairs.model s.monic s.degree ho (s.interpolate t ho) hc
  exact hh.impossible

end J2.Fourteen360
