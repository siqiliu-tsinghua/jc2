module

public import J2.ThreeNineteen.Quint
public import J2.DoubleTests.Exclude
public import J2.Residue.RamifiedBound

/-! # The fourth trace has pole order at most three at a point of mass seventy -/

@[expose] public section
noncomputable section
namespace J2.ThreeSeventyNine
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]}
variable {A : K[X]}

theorem double_bound (h : Branch P Q H z 126 2 3 70 21 7 2 7 5 2)
    (hp : Top (axis 1) P 42) (hr : Fraction P (Q^3) 42 A R)
    (hd : A*slice P 42 ≠ 0) (hn : slice R 41 ≠ 0) :
    (A*slice P 42).rootMultiplicity 0 ≤ (slice R 41).rootMultiplicity 0 + 3 := by
  obtain ⟨U,V,T,S,J,g,hw,_,_,_,hx⟩ := h.power_piece hp (by decide) (e := 56)
    rfl (N := 256) (by decide) hr
  have small := (DoubleTests.roots h (by decide) (by decide +kernel)).small
  have h₃ : X^50 ∣ slice S 41 := by
    refine X_pow_dvd_iff.mpr fun i hi => ?_
    rw [slice_coeff]
    by_contra hu
    obtain ⟨w,k,B,Y,hk,_,hz,hy,hb,he⟩ := hw.pole (by decide) (by omega : i < 256) hu
    rw [g.first,order_pow g.monic.ne_zero] at hz
    by_cases hm : (GD.unitLeading (col H)).rootMultiplicity w = 2
    · rw [hm] at hz
      subst k
      obtain ⟨_,_,path,_,t⟩ := (g.chart hm (by decide)).forced
        (by decide +kernel) (by decide : Nat.Coprime 10 3) (by decide)
      rw [map_pow] at hy
      have hv : Value (center w U) (center w V^3) 4 256 i (entry Y i 3) := ⟨_,_,hy,hb,rfl⟩
      exact he ((hv.power_shifts (by decide) path).early (by decide) t.ap t.bp t.first
        (t.second.inward_power 3) (by omega) (by decide))
    have := small w
    have hv := hy.power_weight hk hb (by omega : i+2*(2*7) < 256) he
      ((g.source.power 3).centered w) (by omega)
    rw [show k = 2 by omega] at hv
    omega
  have hu := hx.ramified_bound (by decide) hd hn (by decide) h₃
  norm_num at hu
  omega

end J2.ThreeSeventyNine
