module

public import J2.Seven348.Triple.Primitive
public import J2.GD.Jet.Quotient

/-! # The first two rows of the cleared quotient -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Triple
open Polynomial Poles Residue
open scoped Classical

open Cleared

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R Z : Plane K} {f M U B D E T G : K[X]} {z r J ε : K} {s : Finset K} {n i k : ℕ}

theorem early (h : Sites P Q R f J s M) : Moment.Quiet P Q 48 2 := by
  have hs : PowerSource P Q 8 12 3 := by simpa using h.source.multiple 1
  apply Moment.quiet_of_charts (r := 21) h.table.monic (by decide) (by decide : 0 < 1)
    (by decide : 0 < 2) hs
  intro z k hk ht
  rw [h.first,order_pow h.monic.ne_zero] at ht
  by_cases hz : z ∈ s
  · left
    rw [h.order _ hz] at ht
    subst k
    exact ⟨(h.tie hz).first,(h.tie hz).second,fun i hi => by omega⟩
  have := h.light _ hz
  rw [show k = 2 by omega]
  right
  exact ⟨by decide,fun i hi => by omega⟩

theorem initial (h : Sites P Q R f J s M) (c : Clearing P Q Z s n)
    (hd : coeffX P 1 = nodes s^12*M*D) :
    coeffX Z 0 = nodes s^14*M ∧ 2*coeffX Z 1 = nodes s^12*D := by
  have hq : Bound (axis 1) Q 72 := h.table.second.axis_of_level (by decide)
  obtain ⟨W,_,_,hc⟩ := (early h).clear h.table.monic (by decide) hq
  obtain ⟨hw,hs⟩ := GD.quotient_square (by decide : 0 < 4) (by decide : 0 < 2)
    h.monic.ne_zero (by rw [h.degree]; decide) h.first h.second (z := 0)
    (show x K^2 ∣ localJac 8 12 P Q by
      rw [show localJac 8 12 P Q = MvPolynomial.C J*x K^17 from h.equation]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide)) _) hc
    (by intro i hi hi' k; rw [h.leftRoot]; omega)
  have ht : x K^2 ∣ Z-den s*W := by
    apply x_pow_cancel (P := P) (by rw [h.first]; exact pow_ne_zero _ h.monic.ne_zero)
    rw [show P*(Z-den s*W) = den s*(Q-P*W)-(den s*Q-P*Z) by ring]
    exact (dvd_mul_of_dvd_right hc _).sub ((pow_dvd_pow _ (by decide : 2 ≤ 8)).trans c.relation)
  have he := coeffX_eq hs (by decide : 1 < 2)
  simp only [sq,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    Nat.reduceSub,coeffX_zero,hw] at he
  constructor
  · rw [coeffX_eq ht (by decide : 0 < 2),den,coeffX_vertical_mul,coeffX_zero,hw,h.factor]
    ring
  rw [coeffX_eq ht (by decide : 1 < 2),den,coeffX_vertical_mul]
  apply mul_left_cancel₀ h.top.ne_zero
  rw [hd,h.factor] at he
  linear_combination -he

end J2.Seven348.Triple
