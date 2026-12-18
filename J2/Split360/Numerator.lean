module

public import J2.Split360.Factors

/-! # The linear and quadratic residual numerators -/

@[expose] public section
noncomputable section
namespace J2.Split360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w e x₀ y₀ J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}

structure Numerators (P : Plane K) (b e : K) (L H : K[X]) : Prop where
  first : Z P = (X-C e)^29*pair b^205*L
  next : U4 P = (X-C e)^58*pair b^410*H
  simple : L.eval e ≠ 0
  small : L.natDegree ≤ 1
  square : H.natDegree ≤ 2
  relation : pair b ∣ 21*H-L^2

theorem Board.numerators (h : Board P Q T b e u v J) :
    ∃ L H, Numerators (topY 45 (MvPolynomial.C u*P)) b e L H := by
  let R := topY 45 (MvPolynomial.C u*P)
  have hy := ((h.horizontal.minimal.horizontal h.horizontal.left).bound.C_mul u)
  obtain ⟨hZ,hT⟩ := h.degrees
  have hz : (Z R).natDegree ≤ 29+2*205+1 := by
    rw [Z,show R = _ from rfl,topRow hy (by decide : 0+45 = 3*15),
      topRow hy (by decide : 1+44 = 3*15),topRow hy (by decide : 2+43 = 3*15)]
    exact hZ
  have ht : (U4 R).natDegree ≤ 58+2*410+2 := by
    rw [U4,show R = _ from rfl,topRow hy (by decide : 0+45 = 3*15),
      topRow hy (by decide : 1+44 = 3*15),topRow hy (by decide : 2+43 = 3*15),
      topRow hy (by decide : 3+42 = 3*15),topRow hy (by decide : 4+41 = 3*15)]
    exact hT
  have hh : (shape b e^5).rootMultiplicity e = 5 := by
    rw [← h.mother,GD.unit_order h.horizontal.ne,h.simple]
  obtain ⟨z₁,u₁,d₁⟩ := atDense h.chart hh (t := 0)
    (by rw [← h.mother,GD.unit_order h.horizontal.ne,h.horizontal.order_zero h.centered])
  obtain ⟨z₂,u₂,d₂⟩ := atDense h.chart hh (t := b)
    (by rw [← h.mother,GD.unit_order h.horizontal.ne,h.second])
  obtain ⟨z₃,hn,u₃⟩ := h.atLight
  obtain ⟨L,hL,hd⟩ := weight h.left h.right h.distinct z₁ z₂ z₃ hz
  obtain ⟨H,hH,hk⟩ := weight h.left h.right h.distinct u₁ u₂ u₃ ht
  obtain ⟨h₀,h₁⟩ := cancel_row (X_sub_C_ne_zero e)
    (show pair b ≠ 0 from mul_ne_zero X_ne_zero (X_sub_C_ne_zero _)) hL hH
  refine ⟨L,H,hL,hH,untwist hL hn,hd,hk,h₁ (finite h.left h.right h.distinct d₁ d₂ ?_)⟩
  have hc : ((X-C e)^58).comp (X+C e) ∣ (21*U4 R-Z R^2).comp (X+C e) :=
    map_dvd (compRingHom (X+C e)) h₀
  rw [pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right] at hc
  exact hc

end J2.Split360
