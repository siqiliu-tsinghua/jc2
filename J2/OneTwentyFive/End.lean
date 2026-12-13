module

public import J2.OneTwentyFive.Terminal
public import J2.OneTwentyFive.Clock

/-! # The two configurations in degree 125 -/

@[expose] public section
noncomputable section
namespace J2.OneTwentyFive
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q R H : Plane K} {z J : K} {f : Polynomial K}

theorem impossible (h : Input P Q R f J) (hz : f.rootMultiplicity z = 2)
    (h₀ : f.rootMultiplicity 0 = 1) : False := by
  have hz₀ : z ≠ 0 := fun e => by rw [e,h₀] at hz; contradiction
  have hv := h.vanish (E := 75) (F := 125) (i := 12) (u := 54) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨g,U,V,v,gm,gd,gu,hg,hV,e₁,hv₁,he⟩ := (h.table.forward 50).at_root h.first
    h.monic h.degree hz (by decide) (by decide) (by decide) (by decide : 12 < 50)
  have cv := single h hz hg gu hv₁
  have vn : v ≠ 0 := by
    intro e
    apply mul_ne_zero (by norm_num : (-8:K) ≠ 0) h.jn
    rw [← cv,e]; ring
  have hh : entry V 12 (3*(5-2)-1) ≠ 0 := fun e => vn (by rw [hv,e,add_zero] at he; exact he.symm)
  have g₀ : g.rootMultiplicity 0 = 1 := by
    rw [hg,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero z)) gm.ne_zero),
      rootMultiplicity_eq_zero (by simp [IsRoot,hz₀]),zero_add] at h₀
    exact h₀
  obtain ⟨w,k,_,_,hk,_,hkw,hf,hW,hB,hr⟩ := hV.local_pole (by decide) (by decide : 12 < 50) hh
  rw [e₁,order_pow gm.ne_zero] at hkw
  rw [h.first,order_pow h.monic.ne_zero] at hf
  have hw : g.rootMultiplicity w = 2 := by
    have ht := not_full_of_order gm.ne_zero (show 0 < g.rootMultiplicity 0 by omega) (by omega) w
    have hl := order_le_degree g w
    by_contra hn
    have h₁ := hW.weight hk hB (by decide : 12+2*(3*5) < 50) hr
      (h.source.centered w) (by omega)
    omega
  have hw' : f.rootMultiplicity w = 2 := by omega
  have hzw : z ≠ w := by
    rintro rfl
    rw [rootMultiplicity_eq_zero gu] at hw
    contradiction
  obtain ⟨S,hS⟩ := h.clock
  have hc := pair hS h.degree h₀ hz hw' hzw
  obtain ⟨t,U',V',v',tm,td,tu,ht,hV',_,hv₂,he'⟩ := hV.at_root e₁
    gm gd hw (by decide) (by decide) (by decide) (by decide : 12 < 50)
  have hzero : entry V' 12 (3*(5-2-2)-1) = 0 := by
    by_contra hn
    have := hV'.global_weight (by decide) (by decide : 12+2*(3*5) < 50) hn h.source (by decide)
    exact absurd this (by decide)
  rw [hv,he',hzero,add_zero] at he
  have hv' : v' = -v := by linear_combination -he
  have hw₀ : w ≠ 0 := fun e => by rw [e,h₀] at hw'; contradiction
  have htx : t = X := by
    have ht₀ := (rootMultiplicity_pos gm.ne_zero).mp (show 0 < g.rootMultiplicity 0 by omega)
    rw [IsRoot,ht,eval_mul,eval_pow,eval_sub,eval_X,eval_C,zero_sub] at ht₀
    have h₁ := (mul_eq_zero.mp ht₀).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr hw₀))
    rw [tm.eq_X_add_C td,coeff_zero_eq_eval_zero,h₁,map_zero,add_zero]
  have hw'₁ : f = (X-C w)^2*((X-C z)^2*X) := by rw [hg,ht,htx]; ring
  have hw'₂ : eval w ((X-C z)^2*X) ≠ 0 := by simp [sub_ne_zero.mpr hzw.symm,hw₀]
  have cv' := single h hw' hw'₁ hw'₂ hv₂
  rw [ht,htx,eval_mul,eval_pow,eval_sub,eval_X,eval_C] at cv
  rw [hv',eval_mul,eval_pow,eval_sub,eval_X,eval_C] at cv'
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (15:K) ≠ 0)
    (pow_ne_zero 3 vn)) (pow_ne_zero 4 (sub_ne_zero.mpr hzw))) hc
  linear_combination cv-cv'

theorem exclude (h : Branch P Q H z 25 3 5 20 5 5 1 5 4 2) : False := by
  obtain ⟨_,_,_,_,_,h',hz,h₀⟩ := input h (γ := 6) rfl (by decide)
  exact impossible h' hz (by have := h.col_zero; omega)

end J2.OneTwentyFive
