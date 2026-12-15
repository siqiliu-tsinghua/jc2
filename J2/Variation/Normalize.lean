module

public import J2.OuterFour.Window

/-! # Removing the integral spectral coefficient before a fourfold terminal chart -/

@[expose] public section
noncomputable section
namespace J2.Variation
open Polynomial Residue Cluster

variable {K : Type*} [Field K] {P Q U V W R T : Plane K}
    {f g p q e h : K[X]} {a c d J z : K} {i j n m l k : ℕ}

open MvPolynomial

def adjust (c : K) (P Q : Plane K) := Q-MvPolynomial.C c*(x K^2*P)

theorem adjust_jac (c : K) (P Q : Plane K) :
    localJac 6 8 P (adjust c P Q) = localJac 6 8 P Q := by
  have hh : localJac 6 8 P (x K^2*P) = 0 := by
    have ht := localJac_pad (by decide : (6:ℤ) ≤ 8) 6 P P
    rw [show localJac 6 6 P P = 0 by unfold localJac; ring,mul_zero] at ht
    exact ht
  rw [adjust,localJac_sub,localJac_C_mul,hh,mul_zero,sub_zero]

theorem power_rel (hj : localJac 6 8 P Q = MvPolynomial.C J*x K^9)
    (he : Q^3-P^4 = x K^i*W) (hi : i < 9) :
    RowRel 6 (24-i) (border P) (border W) := by
  have hq : localJac 6 24 P (Q^3-P^4) =
      (3:Plane K)*Q^2*(MvPolynomial.C J*x K^9) := by
    have h₁ : localJac 6 24 P (Q^3) = (3:Plane K)*Q^2*localJac 6 8 P Q := by
      simpa using localJac_pow 6 8 P Q 3
    have h₂ : localJac 6 24 P (P^4) = 0 := by
      have hh := localJac_pow 6 6 P P 4
      rw [show localJac 6 6 P P = 0 by unfold localJac; ring,mul_zero] at hh
      exact hh
    rw [localJac_sub,h₁,h₂,hj,sub_zero]
  have ht := localJac_pad (by omega : (24:ℤ)-i ≤ 24) 6 P W
  rw [sub_sub_cancel,Int.toNat_natCast] at ht
  rw [he,ht,show 9 = i+(9-i) by omega,pow_add] at hq
  have hv : localJac 6 (24-i) P W = 3*Q^2*MvPolynomial.C J*x K^(9-i) := by
    apply mul_left_cancel₀ (pow_ne_zero i (show x K ≠ 0 from X_ne_zero _))
    linear_combination hq
  have hu := congrArg border hv
  rw [border_localJac,map_mul,map_pow,border_x,zero_pow (by omega : 9-i ≠ 0),mul_zero] at hu
  unfold RowRel
  linear_combination hu

variable [CharZero K]

theorem remove_two (hf : f ≠ 0) (hp : border P = f^3) (hq : border Q = f^4)
    (hj : localJac 6 8 P Q = MvPolynomial.C J*x K^9)
    (he : Q^3-P^4 = x K^2*W) :
    ∃ c : K, x K^3 ∣ (adjust c P Q)^3-P^4 := by
  have ht := power_rel hj he (by decide)
  have hh : RowRel 6 (24-↑(2:ℕ)) (border P) (f^11) := by
    rw [hp,RowRel]
    norm_num [derivative_pow,map_ofNat]
    ring
  obtain ⟨b,hb⟩ : ∃ b, border W = Polynomial.C b*f^11 := by
    by_cases hn : border W = 0
    · exact ⟨0,by simp [hn]⟩
    obtain ⟨b,_,hb⟩ := ht.unique hh (by decide) (hp.trans_ne (pow_ne_zero _ hf)) hn
      (pow_ne_zero _ hf)
    exact ⟨b,hb⟩
  let c := b/3
  let A := MvPolynomial.C c*P
  let S := W-3*A*Q^2+x K^2*(3*A^2*Q-x K^2*A^3)
  have h₀ : border S = 0 := by
    have hc : 3*Polynomial.C c = Polynomial.C b := by
      rw [← map_ofNat Polynomial.C,← map_mul,show 3*c = b by unfold c; ring]
    simp only [S,A,map_sub,map_add,map_mul,map_pow,border_x,border_C,map_ofNat,hp,hq,hb]
    linear_combination -f^11*hc
  use c
  rw [pow_succ]
  refine dvd_trans (mul_dvd_mul_left (x K^2) (x_dvd h₀)) ?_
  exact dvd_of_eq (by unfold S A adjust; linear_combination -he)

theorem remove (hp : border P = f^3) (hq : border Q = f^4)
    (hs : f.rootMultiplicity z = 1) (hd : 0 < f.natDegree)
    (hj : localJac 6 8 P Q = MvPolynomial.C J*x K^9) :
    ∃ c : K, x K^4 ∣ (adjust c P Q)^3-P^4 := by
  have hf := ne_zero_of_natDegree_gt hd
  obtain ⟨W,hw⟩ := OuterFour.window hp hq hs hd hj
  obtain ⟨c,T,ht⟩ := remove_two hf hp hq hj hw
  have hh := power_rel ((adjust_jac c P Q).trans hj) ht (by decide)
  have h₀ : border T = 0 := by
    by_contra hn
    rw [hp] at hh
    have ho := hh.orders (by decide) (pow_ne_zero _ hf) hn (by rw [natDegree_pow]; omega) z
    rw [order_pow hf,hs] at ho
    omega
  refine ⟨c,?_⟩
  rw [ht,pow_succ (x K) 3]
  exact mul_dvd_mul_left _ (x_dvd h₀)

end J2.Variation
