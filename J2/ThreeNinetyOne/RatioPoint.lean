module

public import J2.Cover.Orbit
public import J2.Path.Witness
public import J2.Residue.CarryPowers
public import J2.Residue.ReadZoom
import J2.Residue.RootSum

/-! # Separating the two poles at the (60,390) corner -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Ratio
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R : Plane K} {A B S f g : K[X]} {z a J v : K} {i j : ℕ}

open scoped Classical

structure Point (P Q R : Plane K) (f : K[X]) (z J : K) : Prop extends
    Data 2 13 6 2 9 4 P Q R f J where
  nz : z ≠ 0
  heavy : f.rootMultiplicity z = 7
  origin : f.rootMultiplicity 0 = 2
  left_bound : Bound (inward 3 1) P (-12)
  right_bound : Bound (inward 3 1) Q (-78)

theorem input (g : Routed P Q H z 2 13 21 9 21 9 3 1 6 2 7 ⟨21,3,[]⟩) :
    ∃ P Q R : Plane K, ∃ f z J, Point P Q R f z J := by
  obtain ⟨a,b,W,t,h⟩ := Cover.full_coordinates g.toBranch (γ := 4) rfl rfl
  obtain ⟨w,hw,hz,_⟩ := Cover.orbit g.toBranch
  refine ⟨_,_,_,_,_,_,h,hw,hz w rfl,?_,Cover.original_bound g.toBranch.leading_left.bound a,
    Cover.original_bound g.toBranch.leading_right.bound b⟩
  have hl := Cover.two_orders h.monic.ne_zero hw
  rw [hz w rfl,h.degree] at hl
  have hd := g.toBranch.col_zero.1
  rw [GD.unit_order g.toBranch.col_ne] at hl ⊢
  omega

namespace Point
variable (h : Point P Q R f z J)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem only (w : K) (hw : f.IsRoot w) (hn : w ≠ z) : w = 0 := by
  obtain ⟨p,hp,ht⟩ := order_factor h.monic.ne_zero z
  have hp' : p ≠ 0 := fun he => ht (by rw [he,eval_zero])
  have hx := pow_ne_zero (f.rootMultiplicity z) (X_sub_C_ne_zero z)
  have hd := congrArg natDegree hp
  rw [natDegree_mul hx hp',natDegree_pow,natDegree_X_sub_C,mul_one,h.degree,h.heavy] at hd
  have he (u : K) (hu : u ≠ z) : f.rootMultiplicity u = p.rootMultiplicity u := by
    conv_lhs => arg 2; rw [hp]
    rw [rootMultiplicity_mul (mul_ne_zero hx hp'),rootMultiplicity_eq_zero
      (by simp [IsRoot,sub_ne_zero.mpr hu]),zero_add]
  by_contra hw'
  have hs := Cover.two_orders hp' hw'
  rw [← he w hn,← he 0 h.nz.symm,h.origin] at hs
  have := (rootMultiplicity_pos h.monic.ne_zero).mpr hw
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem origin_zero (hi : i ≤ 11) (hg : i < 9 ∨ X ∣ g)
    (hv : Value (center 0 (P^6)) (center 0 (vertical g*Q)) 24 240 i v) : v = 0 := by
  simp only [center,map_zero,add_zero,subst_id] at hv
  have hp : Bound (inward (3:ℕ) (1:ℕ)) P (-((↑(3:ℕ):ℤ)*↑(4:ℕ))) := h.left_bound
  have hq : Bound (inward (3:ℕ) 1) Q (-↑(78:ℕ)) := h.right_bound
  have hd : x K^78 ∣ zoom 3 1 Q := ⟨_,zoom_eq hq⟩
  by_contra hn
  rcases hg with hg|⟨G,rfl⟩
  · have ht := hv.zoom_min hn (by decide) (by decide) (by decide) (hp.inward_power 6)
      (n := 78) (by rw [map_mul]; exact dvd_mul_of_dvd_right hd _) (by decide)
    omega
  have hy : x K^3 ∣ zoom 3 1 (vertical (X*G)) := by
    rw [map_mul,vertical_X,map_mul]
    exact dvd_mul_of_dvd_left (show x K^3 ∣ zoom 3 1 (y K) from ⟨y K,by simp [zoom]⟩) _
  have ht := hv.zoom_min hn (by decide) (by decide) (by decide) (hp.inward_power 6)
    (n := 3+78) (by rw [pow_add,map_mul]; exact mul_dvd_mul hy hd) (by decide)
  omega

omit [CharZero K] in
theorem read (hi : i ≤ 11) (hg : i < 9 ∨ X ∣ g)
    (hw : AtIndex (P^6) (vertical g*Q) 108 240 i v) :
    Value (center z (P^6)) (center z (vertical g*Q)) 84 240 i v := by
  obtain ⟨d,he,hr⟩ := AtIndex.root_sum (r := 12) (m := 9) hw (c := 1)
    (by rw [map_one,one_mul,map_pow,h.first,← pow_mul]) one_ne_zero h.monic h.degree
    (by decide) (by decide) (by omega)
  have hp : 0 < f.rootMultiplicity z := by rw [h.heavy]; decide
  have hv := hr z ((rootMultiplicity_pos h.monic.ne_zero).mp hp)
  rw [h.heavy] at hv
  rw [← he,Finset.sum_eq_single_of_mem z ((GD.root_mem h.monic.ne_zero).mpr hp)]
  · exact hv
  intro w hw hn
  have ht := (rootMultiplicity_pos h.monic.ne_zero).mp ((GD.root_mem h.monic.ne_zero).mp hw)
  obtain rfl := h.only w ht hn
  have ha := hr 0 ht
  rw [h.origin] at ha
  exact h.origin_zero hi hg ha

end Point

end J2.ThreeNinetyOne.Ratio
