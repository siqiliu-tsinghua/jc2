module

public import J2.Orbit360.Satellites
public import J2.OuterFour.Primitives

/-! # The first primitive and its degree bound -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}


open ClockReduction
open scoped Classical
variable {γ δ : K} {u : Finset K}

theorem first_row (h : border P = f^3) (hn : coeffX P 1 ≠ 0) :
    PowerRow 3 P 1 (coeffX P 1) := by
  obtain ⟨W,hw⟩ := x_dvd (P := P-vertical f^3) (by rw [map_sub,map_pow,border_vertical,h,sub_self])
  have he : P-vertical f^3 = x K^1*W := by rwa [pow_one]
  refine ⟨by decide,hn,vertical f,W,he,?_⟩
  have ht := congrArg (fun R => coeffX R 1) he
  rw [coeffX_sub,coeffX_pad W 1 0,coeffX_zero,← map_pow,coeffX_vertical,ite_eq_right
    (by decide),sub_zero] at ht
  exact ht.symm

variable [CharZero K] [IsAlgClosed K]

theorem Octic.first_mean (h : Octic P Q f J γ δ) (g : Mixed f) :
    ∃ B, coeffX P 1 = 3*f^2*B ∧ B.natDegree ≤ 8 := by
  by_cases hn : coeffX P 1 = 0
  · exact ⟨0,by simp [hn]⟩
  have hp := first_row h.first hn
  have hd : f^2 ∣ coeffX P 1 := by
    refine GD.dvd_of_orders (pow_ne_zero _ h.monic.ne_zero) fun z => ?_
    rw [order_pow h.monic.ne_zero]
    by_cases hz : z = 0
    · subst z
      rw [g.1]
      have ht := h.chart g.1 (by decide)
      have hc : PowerContact 3 P 0 (3*4) 1 3 (center 0 P) :=
        ⟨ht.first,(TwoHundred.central_tie ht).first,fun h' => h'.at_center _⟩
      have := hc.order hp (by decide) (by decide) (by decide)
      omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (g.2 z hz) with hx|hx
    · rw [hx]; omega
    obtain ⟨_,hc⟩ := TwoHundred.satellite (h.chart hx (by decide))
    have := hc.order hp (by decide) (by decide) (by decide)
    omega
  obtain ⟨b,hb⟩ := hd
  let B := C (3⁻¹:K)*b
  have he : coeffX P 1 = 3*f^2*B := by
    have h₁ : 3*C (3⁻¹:K) = 1 := by
      rw [← map_ofNat C,← map_mul,mul_inv_cancel₀ (by norm_num),map_one]
    unfold B
    linear_combination hb-f^2*b*h₁
  refine ⟨B,he,?_⟩
  have hx := h.width
  have hB : B ≠ 0 := fun hz => hn (by rw [he,hz,mul_zero])
  rw [he,mul_assoc,← map_ofNat C,natDegree_C_mul (by norm_num),
    natDegree_mul (pow_ne_zero _ h.monic.ne_zero) hB,natDegree_pow,h.degree] at hx
  omega

theorem Octic.primitive (h : Octic P Q f J γ δ) (g : Mixed f) :
    ∃ N : K[X], N.natDegree ≤ 9 ∧
      coeffX P 1 = 3*f*(f*derivative N-3*derivative f*N) := by
  obtain ⟨B,hb,hd⟩ := h.first_mean g
  obtain ⟨N,hN⟩ := OuterFour.primitive_one h.monic.ne_zero h.first h.jn h.equation hb
  have ht : (GD.theta 3 1 f N).natDegree ≤ f.natDegree+9 := by
    rw [show GD.theta 3 1 f N = -(X*(f*B)) by rw [GD.theta_eq]; norm_num; linear_combination -X*hN,
      natDegree_neg]
    have hl := natDegree_mul_le (p := f) (q := B)
    exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  obtain ⟨c,hc⟩ := GD.integral_part (by rw [h.degree]; decide) (by decide) ht
  refine ⟨_,hc,?_⟩
  rw [map_sub,derivative_C_mul,derivative_pow]
  norm_num [map_ofNat]
  linear_combination hb-3*f*hN

end J2.Orbit360
