module

public import J2.Pair400.Short

/-! # 由二阶整除把三次幂及其一阶导数再提升一阶 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R S T H : Plane K}
    {a b c d e t z w J : K} {f g p q : K[X]} {i j m n l r s k : ℕ}

open GD
variable {D A B L M : K[X]} {W : Plane K}
local notation "MC" => MvPolynomial.C

theorem three_low (P : Plane K) :
    slice (P^3) 0 = (slice P 0)^3 ∧
    slice (P^3) 1 = 3*(slice P 0)^2*slice P 1 ∧
    slice (P^3) 2 = 3*(slice P 0)*((slice P 1)^2+slice P 0*slice P 2) := by
  rw [show P^3 = P*P*P by ring]
  refine ⟨?_,?_,?_⟩ <;> norm_num [slice_mul,Finset.sum_range_succ] <;> ring

theorem improved [CharZero K] (hc : c ≠ 0)
    (h : border P = X) (hn : 1 ≤ n) (hk : n < 10)
    (he : X^(min n 5) ∣ C c*slice (P^3) 2) :
    X^(n+1) ∣ slice (P^3) 0 ∧ X^(n+1) ∣ slice (P^3) 1 := by
  have h₀ : (slice P 0).eval 0 = 0 := by rw [slice_border,h]; simp
  have h₁ : (slice P 1).eval 0 = 1 := by rw [slice_border,h]; simp
  have hu : (C c*3*((slice P 1)^2+slice P 0*slice P 2)).eval 0 ≠ 0 := by
    simp [h₀,h₁,hc]
  have ht : X^(min n 5) ∣ slice P 0 := by
    apply (xpow_cancel hu).mp
    rw [(three_low P).2.2] at he
    convert he using 1
    ring
  have hs : X^(n+1) ∣ (slice P 0)^2 := by
    apply (pow_dvd_pow X (by omega : n+1 ≤ min n 5*2)).trans
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd ht _
  rw [(three_low P).1,(three_low P).2.1,pow_succ (slice P 0) 2]
  exact ⟨dvd_mul_of_dvd_left hs _,dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hs _) _⟩

theorem Depth.improve [CharZero K] (h : Depth a D P) (hc : c ≠ 0)
    (hb : border W = X+C a) (hn : 1 ≤ n) (hk : n < 10)
    (he : x K^n ∣ P-MC c*W^3) :
    X^(n+1) ∣ slice (translateY D (P-MC c*W^3)) 0 ∧
    X^(n+1) ∣ slice (translateY D (P-MC c*W^3)) 1 := by
  have hw : border (translateY D W) = X := by
    rw [translateY,border_subst,map_add,border_y,border_along,h.initial,hb,add_comp,
      X_comp,C_comp,map_neg]
    ring
  have hs := dv_move he D 2
  rw [map_sub,map_mul,map_pow,show translateY D (MC c) = MC c from subst_C ..,
    slice_sub,slice_scale] at hs
  have hd := dvd_sub ((pow_dvd_pow X (min_le_right n 5)).trans h.second)
    ((pow_dvd_pow X (min_le_left n 5)).trans hs)
  rw [sub_sub_cancel] at hd
  obtain ⟨h₀,h₁⟩ := improved hc hw hn hk hd
  rw [map_sub,map_mul,map_pow,show translateY D (MC c) = MC c from subst_C ..,
    slice_sub,slice_sub,slice_scale,slice_scale]
  exact ⟨dvd_sub ((pow_dvd_pow X (by omega)).trans h.bottom) (dvd_mul_of_dvd_right h₀ _),
    dvd_sub ((pow_dvd_pow X (by omega)).trans h.first) (dvd_mul_of_dvd_right h₁ _)⟩
end J2.Pair400
