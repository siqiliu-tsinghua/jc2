module

public import J2.SevenPairs.Angle
public import J2.Residue.ConjugatePair
public import J2.Good.Dilation

/-! # Oddness and the cubic interpolation condition on the seven representatives -/

@[expose] public section
noncomputable section
namespace J2.SevenPairs
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {k D c m n i j l N : ℕ}

open Approx

omit [CharZero K] [IsAlgClosed K] in
theorem Stage.mirror_eq (s : Stage P Q a g) : mirror (lower P) = lower P := by
  have hh := s.tie.first.focus_character_of_dvd (E := 0) (u := 1)
    (by decide) (by decide) (by decide) (-1) (by simp)
  simpa [J2.dilate,mirror,lower] using hh

theorem Stage.odd (s : Stage P Q a g) (ht : border T = stem a g)
    (he : lower P-T^3 = x K^3*W) (hd : (border W).natDegree ≤ 21) :
    (border W).comp (-X) = -(border W) := by
  have hv := congrArg mirror he
  rw [map_sub,s.mirror_eq,map_pow,map_mul,map_pow,show mirror (x K) = -x K by
    simp [mirror],show (-x K)^3 = -(x K^3) by ring] at hv
  have hx : T^3-(mirror T)^3 = x K^3*(-mirror W-W) := by
    linear_combination hv-he
  by_contra hn
  have hn' : border (-mirror W-W) ≠ 0 := by
    rw [map_sub,map_neg,mirror_border,sub_ne_zero]
    exact mt neg_eq_iff_eq_neg.mp hn
  have hr : PowerRow 3 (T^3) 3 (border (-mirror W-W)) :=
    ⟨by decide,hn',_,_,hx,rfl⟩
  have h₀ := hr.degree_of_lift (l := 4) (by decide) (by decide) (ht ▸ s.sd)
    (by rw [sub_self]; exact dvd_zero _) (by decide)
  rw [map_sub,map_neg,mirror_border] at h₀
  have h₁ := h₀.trans (natDegree_sub_le _ _)
  rw [natDegree_neg,natDegree_comp,natDegree_neg,natDegree_X,mul_one] at h₁
  omega

omit [IsAlgClosed K] in
theorem odd_expand (ho : f.comp (-X) = -f) (hd : f.natDegree ≤ 7) :
    ∃ E : K[X], E.natDegree ≤ 3 ∧ f = X*expand K 2 E := by
  have hv (i : ℕ) : f.coeff (2*i) = 0 := by
    have hh := Good.coeff_dilate (-1) f (2*i)
    change (f.comp (C (-1)*X)).coeff (2*i) = _ at hh
    rw [map_neg,map_one,neg_one_mul,ho,coeff_neg,pow_mul,neg_one_sq,one_pow,mul_one] at hh
    linear_combination -hh/2
  obtain ⟨V,hV⟩ := (show X ∣ f from X_dvd_iff.mpr (hv 0))
  have hh := expand_contract_of_support (f := V) (by decide : 0 < 2) (by
    intro i hi
    by_contra hn
    have h := hv ((i+1)/2)
    rw [show 2*((i+1)/2) = i+1 by omega,hV,coeff_X_mul] at h
    exact hi h)
  rw [hh] at hV
  refine ⟨_,?_,hV⟩
  by_cases he : contract 2 V = 0
  · rw [he,natDegree_zero]; decide
  rw [hV,natDegree_mul X_ne_zero ((expand_ne_zero (by decide)).mpr he),natDegree_X,
    natDegree_expand] at hd
  omega

theorem Stage.divide (s : Stage P Q a g) (ho : Plain g)
    (ht : border T = stem a g) (he : lower P-T^3 = x K^3*W)
    (hd : (border W).natDegree ≤ 21) :
    ∃ E : K[X], E.natDegree ≤ 3 ∧ border W = stem a g*(X*expand K 2 E) := by
  have hn : border W ≠ 0 → stem a g ∣ border W := by
    intro hw
    have hr : PowerRow 3 (lower P) 3 (border W) := ⟨by decide,hw,T,W,he,rfl⟩
    apply GD.dvd_of_orders s.sn
    intro z
    rw [s.ord]
    by_cases hz : 0 < g.rootMultiplicity z
    · have hz' := ho.simple hz
      obtain ⟨_,hu⟩ := TwoHundred.satellite (s.child z 1 hz' (by decide))
      have := hu.order hr (by decide) (by decide) (by decide)
      omega
    omega
  by_cases hw : border W = 0
  · exact ⟨0,by simp,by simp [hw]⟩
  obtain ⟨F,hF⟩ := hn hw
  have hF' : F ≠ 0 := by rintro rfl; simp [hF] at hw
  have h₀ := s.odd ht he hd
  have hs : (stem a g).comp (-X) = stem a g := by
    obtain ⟨L,hl,_⟩ := ho
    rw [stem,hl.split,pow_zero,one_mul,expand_eq_comp_X_pow,mul_comp,C_comp,comp_assoc,
      pow_comp,X_comp,neg_sq]
  rw [hF,mul_comp,hs,← mul_neg] at h₀
  rw [hF,natDegree_mul s.sn hF',s.sd] at hd
  obtain ⟨E,hE,he'⟩ := odd_expand (mul_left_cancel₀ s.sn h₀) (by omega)
  exact ⟨E,hE,by rw [hF,he']⟩

def Interpolates (g : K[X]) : Prop :=
  ∃ (E : K[X]) (v : K), E.natDegree ≤ 3 ∧ v ≠ 0 ∧
    ∀ z : K, g.IsRoot z → (z*E.eval (z^2))^3 * (derivative g).eval z = v

theorem Stage.interpolate (s : Stage P Q a g) (h : Input P Q R f J a b) (ho : Plain g) :
    Interpolates g := by
  obtain ⟨T,W,ht,he,hd⟩ := s.reduced h ho
  obtain ⟨E,hE,hW⟩ := s.divide ho ht he hd
  obtain ⟨c,hc,hj⟩ := s.equation
  refine ⟨E,-(9*c/4)/(a^2),hE,div_ne_zero (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (by norm_num) hc) (by norm_num)))
    (pow_ne_zero _ s.sep),?_⟩
  intro z hz
  have hu := ho.simple ((rootMultiplicity_pos s.monic.ne_zero).mpr hz)
  have h₀ := (s.ord z).trans hu
  have hn := (TwoHundred.simple_top (P := lower P) (r := 3) (α := 1)
    (by simpa using s.first) h₀).2
  have hv := simple (s.child z 1 hu (by decide)) s.first s.second hj h₀ he
  have hz' : (stem a g).eval z = 0 := (rootMultiplicity_pos s.sn).mp (by omega)
  rw [hW,derivative_mul,eval_add,eval_mul,eval_mul,eval_mul,eval_X,expand_eval,hz',zero_mul,
    add_zero,mul_pow] at hv
  rw [eq_div_iff (pow_ne_zero _ s.sep)]
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  have h₁ : (derivative (stem a g)).eval z = a^2*(derivative g).eval z := by
    rw [stem,derivative_C_mul,eval_mul,eval_C]
  linear_combination hv-(z*E.eval (z^2))^3*((derivative (stem a g)).eval z)^2*h₁

end J2.SevenPairs
