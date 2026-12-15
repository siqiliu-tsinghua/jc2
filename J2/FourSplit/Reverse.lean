module

public import J2.FourSplit.Orders
public import J2.Moment.Tilt

/-! # The three tilted rows and the determinant on the inner angular edge -/

@[expose] public section
noncomputable section
namespace J2.FourSplit
open Polynomial Residue Moment Cluster

variable {K : Type*} [Field K] {P Q U V G : Plane K}
  {A B C' : Polynomial K} {i j d : ℕ} {z v : K}
variable {Z : Plane K} {J : K}

theorem three {m n l M N k e : ℕ}
    (hp : Trapezoid P l m M) (hq : Trapezoid Q l n N)
    (hz : Trapezoid Z l d e) (hm : 0 < m)
    (hi : m+d = 3+n) (hj : M+e = k+N) (he : x K^(d+1) ∣ y K^k*Q-P*Z) :
    Mark (tilt l m M P) (tilt l n N Q) m (slice (tilt l d e Z) 2) ∧
    Mark (tilt l m M P) (y K*tilt l n N Q) m (slice (tilt l d e Z) 1) ∧
    Mark (tilt l m M P) (y K*(y K*tilt l n N Q)) m (slice (tilt l d e Z) 0) := by
  have hl := tilt_clear hp hq hz hm hi hj he
  rw [show y K^3 = y K*(y K*y K) by ring,mul_assoc,mul_assoc] at hl
  have hu := tilt_height l m M P
  obtain ⟨L,hL,hv,ha⟩ := extract hu hm hl
  obtain ⟨T,hT,ht,hb⟩ := extract hu hm hL
  obtain ⟨W,hW,hw,_⟩ := extract hu hm hT
  exact ⟨⟨hu,W,hW,by rw [hw,hb,ha]⟩,⟨hu,T,hT,by rw [ht,ha]⟩,⟨hu,L,hL,hv⟩⟩

theorem degree (hz : Trapezoid Z 2 7 19) (hw : Bound (inward 1 2) Z (-14))
    (hi : i+j=7) (hd : 5+4*i ≤ d) : (slice (tilt 2 7 19 Z) j).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro u hu
  exact hz.gap (a := 1) (b := 2) (r := 14) hw hi (by omega)

theorem starts {m : ℕ} (hp : border (center z P) = X^m) :
    Starts (center z P) m := by
  constructor <;> rw [hp]
  · exact pow_ne_zero _ X_ne_zero
  simp

variable [CharZero K] [IsAlgClosed K]

theorem constraint (hp : Trapezoid P 2 8 24) (hq : Trapezoid Q 2 12 36)
    (he : localJac 8 12 P Q = MvPolynomial.C J*x K^17) (hn : J ≠ 0)
    (hz : Trapezoid Z 2 7 19) (hw : Bound (inward 1 2) Z (-14))
    (hZ : x K^8 ∣ y K^7*Q-P*Z) (ht : z ≠ 0)
    (hU : border (center z (tilt 2 8 24 P)) = X^8)
    (hV : border (center z (tilt 2 12 36 Q)) = X^12) :
    entry Z 5 4*entry Z 7 0 = entry Z 6 2*entry Z 6 2 := by
  have hj : UnitChart (center z (tilt 2 8 24 P)) (center z (tilt 2 12 36 Q)) 2 3 20 7 4 := by
    refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,starts hU,starts hV,?_⟩
    have h₀ := hp.tilt_eqn hq he (j := 2) (by decide)
    refine ⟨MvPolynomial.C (-J)*(y K+MvPolynomial.C z)^2,?_,?_⟩
    · rw [center,localJac_subst_y,h₀,map_mul,map_mul,map_pow,map_pow,subst_x,subst_y,subst_C,
        show MvPolynomial.pderiv 1 (y K+MvPolynomial.C z) = 1 by simp [y],mul_one]
      change MvPolynomial.C (-J)*x K^93*_ = x K^93*_
      ring
    simp [hn,ht]
  obtain ⟨a,b,c⟩ := three hp hq hz (by decide) rfl (k := 7) rfl hZ
  have hd := determinant hj hU a b c (degree hz hw (i := 5) rfl (by decide))
    (degree hz hw (i := 6) rfl (by decide)) (degree hz hw (i := 7) rfl (by decide))
  simp only [slice_coeff,hz.read (show 5+2=7 from rfl) (show 4+25=19+2*5 from rfl),
    hz.read (show 6+1=7 from rfl) (show 2+29=19+2*6 from rfl),
    hz.read (show 7+0=7 from rfl) (show 0+33=19+2*7 from rfl)] at hd
  exact hd

end J2.FourSplit
