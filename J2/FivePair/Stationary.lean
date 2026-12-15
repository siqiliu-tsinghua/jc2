module

public import J2.FivePair.Read
public import J2.Quintic.Shift

/-! # The unscaled third deformation at a stationary pair of fivefolds -/

@[expose] public section
noncomputable section
namespace J2.FivePair
open Polynomial GD Residue Poles

variable {K : Type*} [Field K] {P Q R S G B W : Plane K} {f : Polynomial K}
    {a b c d e u v t z J : K} {i j k l r s m n E F N : ℕ}

variable {L M H U V W : Plane K → K}

variable {A D T U₀ V₀ f₀ g₀ : K[X]} {u₀ : K}

theorem row_three (h : localJac 4 5 P Q = x K^0*vertical (C J))
    (hp : coeffX P 1 = 0) (hq : coeffX Q 1 = 0) :
    coeffX P 3*derivative (border Q)-5*derivative (coeffX P 3)*border Q+
      4*border P*derivative (coeffX Q 3)-2*derivative (border P)*coeffX Q 3 = 0 := by
  have hh := congrArg (fun Z => coeffX Z 3) h
  rw [coeffX_x_vertical] at hh
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_radial] at hh
  norm_num [hp,hq] at hh ⊢
  linear_combination hh

theorem coeffX_y (P : Plane K) (i : ℕ) : coeffX (y K*P) i = X*coeffX P i := by
  simpa only [vertical_X] using coeffX_vertical_mul X P i

theorem third_amplitudes (ha : (border P).natDegree = 20)
    (hp : coeffX P 1 = 0) (hq : coeffX Q 1 = 0)
    (hd : AtIndex P (y K*Q) 20 16 3 v) (hs : AtIndex (P^2) (Q^2) 40 16 3 0) :
    Residue.Amplitude (border P^2) (X*(border P*coeffX Q 3-coeffX P 3*border Q)) v ∧
    Residue.Amplitude ((border P^2)^2) (border P^2*(border Q*coeffX Q 3+coeffX Q 3*border Q)-
      (border P*coeffX P 3+coeffX P 3*border P)*border Q^2) 0 := by
  have h₁ := hd.third (by decide) (by decide) ha hp (by rw [coeffX_y,hq,mul_zero])
  rw [map_mul,border_y,coeffX_y] at h₁
  have h₂ := hs.third (by decide) (by decide) (by rw [map_pow,natDegree_pow,ha])
    (by simp [sq,first_product,hp]) (by simp [sq,first_product,hq])
  rw [map_pow,map_pow,show coeffX (P^2) 3 = _ from by rw [sq,third_product hp hp],
    show coeffX (Q^2) 3 = _ from by rw [sq,third_product hq hq]] at h₂
  refine ⟨?_,h₂⟩
  convert h₁ using 1
  ring

theorem stationary [CharZero K] {w : K}
    (h : TwoEighty.Five (border P) (border Q) f₀ g₀ u J) (hj : J ≠ 0)
    (hn : Normalized f₀ a c d e t) (hsrc : localJac 4 5 P Q = x K^0*vertical (C J))
    (hp : coeffX P 1 = 0) (hq : coeffX Q 1 = 0)
    (hd : AtIndex P (y K*Q) 20 16 3 v) (hs : AtIndex (P^2) (Q^2) 40 16 3 0)
    (hu : (coeffX P 3).natDegree ≤ 21)
    (hl : X ∣ coeffX P 3) (hr : X^2 ∣ coeffX Q 3)
    (hb : 5*b^3+6*b^2+20*b+120 = 0)
    (htop : w*(coeffX P 3).coeff 21 = -4*(5+b)*u^4)
    (hamp : w*v = 3*(u*t^2/4)) : False := by
  have he := wedge_theta (J := J) (by simpa using h.eqn) (row_three hsrc hp hq)
  have hv : X^2 ∣ wedge (border P) (border Q) (coeffX P 3) (coeffX Q 3) := by
    apply dvd_sub _ (dvd_mul_of_dvd_right hr _)
    rw [sq]
    exact mul_dvd_mul (dvd_mul_of_dvd_right (X_dvd_iff.mpr
      (h.second 0 (by decide) (by decide))) _) hl
  obtain ⟨s,V,W,k,ht⟩ := compress h hj hu hv he
  have hdeg := wedge_degree h.da hu he
  obtain ⟨h₁,h₂⟩ := third_amplitudes h.da hp hq hd hs
  exact ht.impossible h hj hn hu (first_amplitude h.da hdeg h₁)
    (second_amplitude h.da h.db hdeg h₂) hb htop hamp

end J2.FivePair
