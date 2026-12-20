module

public import J2.Poles.GroupMoments
public import J2.MomentOrder.Ceiling
public import J2.Poles.Cancel
public import J2.TwoNinetyFour.Fifth
public import J2.Cover.Representatives
public import J2.Cover.Recover

/-! # The quadratic moment on the fourfold cover -/

@[expose] public section
noncomputable section
namespace J2.Five399
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD
open scoped Classical

variable {w t e x₁ x₂ r s : K}

variable [CharZero K] [IsAlgClosed K]

def Orders (f : K[X]) := ∀ z : K, f.rootMultiplicity z = 5 ∨ f.rootMultiplicity z ≤ 2

theorem light (h : Data 2 3 7 3 49 11 P Q R f J) (hi : i ≤ 8)
    (hz : 0 < f.rootMultiplicity z) (hl : f.rootMultiplicity z ≤ 2)
    (hv : Value (center z P) (center z (G*Q)) (2*f.rootMultiplicity z) 128 i v) :
    v = 0 := by
  obtain ⟨_,_,hp,hq,hr⟩ := hv
  by_contra hn
  have := hp.power_weight (by omega) hq (by omega : i+2*(2*7) < 128)
    (hr.trans_ne hn) ((h.source.multiple G).centered z) (by omega)
  have hm := mul_le_mul_of_nonneg_right (show (↑(2*7:ℕ)+i-↑(3*7:ℕ):ℤ) ≤ 1 by omega)
    (show 0 ≤ (↑(2*f.rootMultiplicity z:ℕ):ℤ) by omega)
  omega

theorem early (h : Data 2 3 7 3 49 11 P Q R f J) (hs : Orders f) (hi : i ≤ 7)
    (hv : AtIndex P (G*Q) 98 128 i v) : v = 0 := by
  have hb : border P = C 1*f^2 := by simpa using h.first
  obtain ⟨w,he,hr⟩ := hv.root_sum hb
    one_ne_zero h.monic h.degree (by decide) (by decide) (by omega)
  rw [← he]
  refine Finset.sum_eq_zero fun z hm => ?_
  have hz := (root_mem h.monic.ne_zero).mp hm
  have ht := hr _ ((rootMultiplicity_pos h.monic.ne_zero).mp hz)
  rcases hs z with hx|hx
  · rw [hx] at ht
    exact weight_early (h.chart hx (by decide)) (by decide +kernel)
      (by decide : Nat.Coprime 4 3) rfl (by omega) (by decide) ht
  exact light h (by omega) hz hx ht

theorem moment (h : Data 2 3 7 3 49 11 P Q R f J) (hs : Orders f) :
    AtIndex P (y K^2*Q) 98 128 8 0 := by
  rw [← vertical_X,← map_pow]
  refine MomentOrder.top_test h.table (by decide) (by decide) h.source (by decide)
    (E' := 1064) rfl (F' := 1596) rfl (by decide) (natDegree_X_pow _) (monic_X_pow _)
    (by decide) ?_
  intro j hj i hi
  exact ⟨X^j,monic_X_pow _,natDegree_X_pow _,fun _ => early h hs (by omega)⟩

theorem fourth (h : Data 2 3 7 3 49 11 P Q R f J) (hz : f.rootMultiplicity z = 5)
    (hv : Value (center z P) (center z Q) 10 128 8 v) :
    4*v^4*amplitude f 5 z = -(2*J) := by
  obtain ⟨L,hL,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hL
  obtain ⟨A,B,W,hf,hw,he,hd⟩ := (h.chart hz (by decide)).contribution h.first h.second
    (h.centered z) (a := 4) (b := 3) (d := 1) (by decide +kernel) (by decide) rfl rfl
    (by decide) rfl (by decide) hL hv
  rw [amplitude_factor hL]
  apply TwoNinetyFour.amplitude _ (mul_ne_zero (by norm_num) h.jn) hw he hd
  convert hf using 1
  push_cast
  ring

end J2.Five399
