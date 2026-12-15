module

public import J2.FivePairs.Weight

/-! # The error at the first attainable corner is even and leaves four free degrees -/

@[expose] public section
noncomputable section
namespace J2.FivePairs
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {k D c m n i j l N : ℕ}

open Approx

open SevenPairs Opposite

structure Lift (P : Plane K) (a b : K) (g : K[X]) (T W : Plane K) : Prop where
  top : border T = face a g
  zero : entry T 3 0 = 0
  eqn : product b (lower P)-T^3 = x K^3*W
  low : (border W).natDegree ≤ 36

theorem exists_lift (s : Stage P Q a g) (h : Input P Q R f J a b) (c : Split g L) :
    ∃ T W, Lift P a b g T W := by
  obtain ⟨U,hu,V,hv⟩ := cube s c b
  have hd : (border U).natDegree = 2*2+1+14 := hu ▸ degree s
  obtain ⟨S,hs,hz⟩ := s.forward_weighted h (by decide : 2 ≤ 2) hd ⟨V,hv⟩
  have he : focus 1 2 (3*(2*2+1+14)) ((balanced 2 b)^3*P)-U^3 = x K^3*V := by
    rw [s.weighted]; exact hv
  obtain ⟨T,W,_,_,ht,ht',hw,hw'⟩ := Approx.trim (M := 36) (by decide) (by decide)
    (by decide) (by decide) (h.starts 2) (s.bound 2 b) (by decide) hs (by decide) hz hd he (by decide)
  rw [s.weighted] at hw
  exact ⟨T,W,ht.trans hu,ht',hw,hw'⟩

namespace Lift
variable (d : Lift P a b g T W)
include d

theorem even (s : Stage P Q a g) : (border W).comp (-X) = border W := by
  have hh : mirror (weight b) = -weight b := by
    simp [weight,balanced,mirror]; ring
  have hv := congrArg mirror d.eqn
  have he : mirror (product b (lower P)) = -product b (lower P) := by
    rw [product,map_mul,map_pow,hh,s.mirror_eq]; ring
  rw [map_sub,he,map_pow,map_mul,map_pow,show mirror (x K) = -x K by simp [mirror]] at hv
  have hx : T^3-(-mirror T)^3 = x K^3*(mirror W-W) := by
    linear_combination -hv-d.eqn
  by_contra hn
  have hn' : border (mirror W-W) ≠ 0 := by
    rw [map_sub,mirror_border]; exact sub_ne_zero.mpr hn
  have hr : PowerRow 3 (T^3) 3 (border (mirror W-W)) :=
    ⟨by decide,hn',_,_,hx,rfl⟩
  have h₀ := hr.degree_of_lift (l := 4) (by decide) (by decide) (d.top ▸ degree s)
    (by rw [sub_self]; exact dvd_zero _) (by decide)
  rw [map_sub,mirror_border] at h₀
  have h₁ := h₀.trans (natDegree_sub_le _ _)
  rw [natDegree_comp,natDegree_neg,natDegree_X,mul_one] at h₁
  have := d.low
  omega

theorem divide (s : Stage P Q a g) (h : Split g L) :
    ∃ E : K[X], E.natDegree ≤ 4 ∧ border W = X^14*g*expand K 2 E := by
  by_cases hw : border W = 0
  · exact ⟨0,by simp,by simp [hw]⟩
  have hr : PowerRow 3 (product b (lower P)) 3 (border W) :=
    ⟨by decide,hw,_,_,d.eqn,rfl⟩
  have hn := mul_ne_zero (pow_ne_zero 14 X_ne_zero) s.monic.ne_zero
  have hs : X^14*g ∣ border W := by
    apply GD.dvd_of_orders hn
    intro z
    rw [rootMultiplicity_mul hn]
    by_cases hz : z = 0
    · subst z
      rw [row_order_zero,natTrailingDegree_X_pow,h.middle]
      exact inside (h.zero s) hr le_rfl
    rw [rootMultiplicity_eq_zero (by simp [hz]),zero_add]
    by_cases hm : 0 < g.rootMultiplicity z
    · have he := h.outer hz hm
      have hh := outside (s.child z 1 he (by decide)) hz hr
      omega
    omega
  obtain ⟨F,hF⟩ := hs
  have hF' : F ≠ 0 := by rintro rfl; simp [hF] at hw
  have h₀ := d.even s
  have ht : (X^14*g).comp (-X) = X^14*g := by
    rw [h.split,expand_eq_comp_X_pow,mul_comp,mul_comp,comp_assoc,pow_comp,X_comp,
      pow_comp,X_comp,pow_comp,X_comp,neg_sq,Even.neg_pow (by decide : Even 14),
      Even.neg_pow (by decide : Even 4)]
  rw [hF,mul_comp,ht] at h₀
  have hv := mul_left_cancel₀ hn h₀
  have hh := expand_contract_of_support (f := F) (by decide : 0 < 2) (by
    intro i hi
    by_contra he
    have ho := Nat.not_even_iff_odd.mp (by simpa only [even_iff_two_dvd] using he)
    have hj := Good.coeff_dilate (-1) F i
    change (F.comp (C (-1)*X)).coeff i = _ at hj
    rw [map_neg,map_one,neg_one_mul,hv,ho.neg_pow,one_pow,mul_neg_one] at hj
    exact hi (by linear_combination hj/2))
  have hd := d.low
  rw [hF,natDegree_mul hn hF',natDegree_mul (pow_ne_zero _ X_ne_zero) s.monic.ne_zero,
    natDegree_X_pow,s.degree,hh,natDegree_expand] at hd
  exact ⟨contract 2 F,by omega,by rw [hF,← hh]⟩

end Lift

end J2.FivePairs
