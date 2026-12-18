module

public import J2.Split360.Rows
public import J2.ThreeTwentyThree.Conjugates
public import J2.Residue.Ramify

/-! # The first two residues of the swapped ratio -/

@[expose] public section
noncomputable section
namespace J2.Split360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w e x₀ y₀ J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}

theorem weighted (h : Face 3 4 5 3 15 P Q f J)
    (hm : ∀ t : K, f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 7)
    (hi : i < 10) (hv : AtIndex Q (G*P^2) (4*15) 100 i v) : v = 0 := by
  obtain ⟨w,he,hw⟩ := hv.root_sum (c := 1) (by rw [map_one,one_mul,h.second])
    one_ne_zero h.monic h.degree (by decide) (by decide) (by omega)
  rw [← he]
  refine Finset.sum_eq_zero fun t ht => ?_
  have hp := (GD.root_mem h.monic.ne_zero).mp ht
  have h₀ := hw t ((rootMultiplicity_pos h.monic.ne_zero).mp hp)
  rcases hm t with hl|hh
  · rw [show f.rootMultiplicity t = 1 by omega] at h₀
    obtain ⟨_,_,hu,hb,hr⟩ := h₀
    by_contra hn
    have hs : PowerSource Q (G*P^2) 20 30 3 :=
      ⟨P,15,2,dvd_mul_left _ _,rfl,h.source.swap⟩
    have := hu.power_weight (by decide) hb (by omega : i+2*20 < 100) (hr.trans_ne hn)
      (hs.centered t) (by decide)
    omega
  have hc := h.chart hh (by decide)
  obtain ⟨_,_,path,_,u⟩ := hc.forced (a := 2) (b := 3) (by decide +kernel) (by decide) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial hc (by decide)
  rw [hh,map_mul,map_pow] at h₀
  have hw' := (nonpos (center t G) 2 3).mul (u.first.inward_power 2)
  rw [zero_add] at hw'
  exact h₀.early (by decide) u.ap u.bp u.second hw' (by omega) (by decide)

omit [CharZero K] [IsAlgClosed K] in
theorem limit (h : Expansion (expand K 2 f) (expand K 2 g) p n 100) (hg : g ≠ 0)
    (hf : f ≠ 0) (hw : X^10 ∣ p) :
    2*g.rootMultiplicity 0+10 ≤ 2*f.rootMultiplicity 0+n := by
  obtain ⟨U,S,c,hc,hu,he,ht⟩ := h.data
  have hU : U ≠ 0 := fun h => hu (by rw [h,eval_zero])
  have hx := pow_ne_zero n (X_ne_zero (R := K))
  have hr := (expand_ne_zero (by decide : 0 < 2)).mpr hf
  have hd := (expand_ne_zero (by decide : 0 < 2)).mpr hg
  have hs : S ≠ 0 := by
    intro hh
    rw [hh,mul_zero] at he
    exact mul_ne_zero (mul_ne_zero hx hr) hU he
  have hj := xt_of_dvd hs ((dvd_sub_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hw (C c)) U)).mp
    ((pow_dvd_pow X (by decide : 10 ≤ 100)).trans ht))
  have he' := congrArg natTrailingDegree he
  rw [natTrailingDegree_mul (mul_ne_zero hx hr) hU,natTrailingDegree_mul hx hr,
    natTrailingDegree_X_pow,xt_zero hu,natTrailingDegree_mul hd hs,
    ← row_order_zero,← row_order_zero (expand K 2 g),order_ramify (by decide) hf,order_ramify (by decide) hg] at he'
  omega

end J2.Split360
