module

public import J2.Sixteen400.Defect

/-! # Removing the fifth and sixth errors at all the simple roots -/

@[expose] public section
noncomputable section
namespace J2.Sixteen400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

variable {Z M N : Plane K}

private theorem cancel (ht : border T ≠ 0) (h : T ∣ x K^n*U) : T ∣ U := by
  obtain ⟨V,hV⟩ := h
  obtain ⟨R,hR⟩ := x_pow_cancel ht (show x K^n ∣ T*V from ⟨U,hV.symm⟩)
  rw [hR,mul_left_comm T] at hV
  exact ⟨R,mul_left_cancel₀ (pow_ne_zero n (MvPolynomial.X_ne_zero _)) hV⟩

variable [CharZero K] [IsAlgClosed K]

structure Sites (T : Plane K) : Prop where
  ne : border T ≠ 0
  simple : ∀ z : K, 0 < (border T).rootMultiplicity z → (border T).rootMultiplicity z = 1

namespace Sites

omit [CharZero K] in
theorem divide (h : Sites T) (he : ∀ z : K, (border T).eval z = 0 → (border U).eval z = 0) :
    ∃ A B : Plane K, U = T*A+x K*B := by
  have hd : border T ∣ border U := by
    by_cases hu : border U = 0
    · rw [hu]; exact dvd_zero _
    refine GD.dvd_of_orders h.ne fun z => ?_
    by_cases hz : 0 < (border T).rootMultiplicity z
    · rw [h.simple z hz]
      exact (rootMultiplicity_pos hu).mpr (he z ((rootMultiplicity_pos h.ne).mp hz))
    omega
  obtain ⟨p,hp⟩ := hd
  obtain ⟨B,hB⟩ := x_dvd (show border (U-T*vertical p) = 0 by
    rw [map_sub,map_mul,border_vertical,hp,sub_self])
  exact ⟨vertical p,B,by rw [← hB];ring⟩

theorem square (h : Sites T) (he : T ∣ 2*U^2+x K^(n+2)*S) :
    ∃ A B : Plane K, U = T*A+x K*B ∧ T ∣ 2*B^2+x K^n*S := by
  obtain ⟨A,B,hb⟩ := h.divide (U := U) (by
    intro z hz
    obtain ⟨C,hC⟩ := he
    have he' := congrArg (eval z) (congrArg border hC)
    simp [hz,map_ofNat] at he'
    exact he')
  refine ⟨A,B,hb,cancel h.ne (n := 2) ?_⟩
  obtain ⟨C,hC⟩ := he
  rw [hb,pow_add] at hC
  refine ⟨C-2*A*(T*A+2*x K*B),?_⟩
  linear_combination hC

omit [CharZero K] in
theorem regular (h : Sites T) (hb : ∀ z, (border T).eval z = 0 → (border M).eval z ≠ 0)
    (he : T ∣ M*U+x K^(n+1)*S) :
    ∃ A B : Plane K, U = T*A+x K*B ∧ T ∣ M*B+x K^n*S := by
  obtain ⟨A,B,hB⟩ := h.divide (U := U) (by
    intro z hz
    obtain ⟨C,hC⟩ := he
    have he' := congrArg (eval z) (congrArg border hC)
    simpa [hz,hb z hz] using he')
  refine ⟨A,B,hB,cancel h.ne (n := 1) ?_⟩
  obtain ⟨C,hC⟩ := he
  rw [hB,pow_succ] at hC
  refine ⟨C-M*A,?_⟩
  linear_combination hC

end Sites

theorem separate (h : Sites T) (hs : ∀ z, (border T).eval z = 0 → (border S).eval z ≠ 0)
    (he : T^2*G = 2*U^2+2*x K^3*M*T*U+x K^4*S) :
    ∃ A B : Plane K, U = T^2*A+x K^2*B ∧ border T^2 ∣ 2*border B^2+border S := by
  obtain ⟨A,V,hV,hv⟩ := h.square (n := 2) (U := U) (S := S)
    ⟨T*G-2*x K^3*M*U,by linear_combination -he⟩
  obtain ⟨B,W,hW,hw⟩ := h.square (n := 0) hv
  rw [pow_zero,one_mul] at hw
  obtain ⟨C,hC⟩ := hw
  let D := A+x K*B
  have hd : U = T*D+x K^2*W := by rw [hV,hW];unfold D;ring
  have hn (z : K) (hz : (border T).eval z = 0) : (border (4*W)).eval z ≠ 0 := by
    intro hh
    simp [map_ofNat] at hh
    apply hs z hz
    simpa [hz,hh] using congrArg (eval z) (congrArg border hC)
  have hk : T ∣ 4*W*D+x K^2*(C+2*x K*M*W) := by
    apply cancel h.ne (n := 2)
    refine ⟨G-2*D^2-2*x K^3*M*D,?_⟩
    apply mul_left_cancel₀ (show T ≠ 0 by intro e;exact h.ne (by rw [e,map_zero]))
    rw [hd] at he
    linear_combination -he-x K^4*hC
  obtain ⟨L,X₁,h₁,hx⟩ := h.regular hn (n := 1) hk
  obtain ⟨N,X₂,h₂,_⟩ := h.regular hn (n := 0) hx
  let I := L+x K*N
  let Z := W+T*X₂
  have ht : U = T^2*I+x K^2*Z := by rw [hd,h₁,h₂];unfold I Z;ring
  have hh : T^2 ∣ 2*Z^2+S+2*x K*M*T*Z := by
    apply cancel (by rw [map_pow];exact pow_ne_zero 2 h.ne) (n := 4)
    refine ⟨G-2*I*(T^2*I+2*x K^2*Z)-2*x K^3*M*T*I,?_⟩
    rw [ht] at he
    linear_combination -he
  obtain ⟨Y,hY⟩ := hh
  exact ⟨I,Z,ht,border Y,by simpa [map_ofNat] using congrArg border hY⟩

end J2.Sixteen400
