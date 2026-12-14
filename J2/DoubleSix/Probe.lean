module

public import J2.DoubleSix.Weights
public import J2.DoubleSix.Split

/-! # An odd cubic test isolating either triple root -/

@[expose] public section
noncomputable section
namespace J2.DoubleSix
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}

def probe (z t : K) : Plane K :=
  y K*(y K^2-MvPolynomial.C z^2)-MvPolynomial.C (2*z^2*t)*x K

def testAt (z t : K) : Plane K :=
  (x K*y K+MvPolynomial.C z)*y K*(x K*y K+2*MvPolynomial.C z)-MvPolynomial.C (2*z^2*t)

theorem probe_test (z t : K) : WeightTest (probe z t) 3 := by
  unfold probe
  rw [sq (MvPolynomial.C z)]
  exact (WeightTest.Y.mul (WeightTest.Y.sqr.sub ((WeightTest.const z).mul (WeightTest.const z))
    (by decide) (by decide))).sub ((WeightTest.const _).mul WeightTest.X) (by decide) (by decide)

theorem probe_zoom (z t : K) :
    zoom 1 1 (center z (probe z t)) = x K^1 * testAt z t := by
  simp only [zoom,center,probe,testAt,map_sub,map_pow,map_mul,map_add,
    subst_x,subst_y,subst_C,pow_one]
  ring

theorem probe_root [CharZero K] (hz : z ≠ 0) (t u : K) :
    (border (testAt z t)).eval u = 0 ↔ u = t := by
  simp only [testAt,map_mul,map_add,map_sub,border_x,border_y,border_C,
    eval_mul,eval_sub,eval_add,eval_C,eval_X,map_ofNat,eval_ofNat,eval_zero]
  rw [show ((0:K)*u+z)*u*(0*u+2*z)-2*z^2*t = 2*z^2*(u-t) by ring]
  simp [hz,sub_eq_zero]

variable [CharZero K] [IsAlgClosed K]

theorem Integral.probe (h : Integral (center a P) (center a Q) H z t)
    (g : Mother P Q f J a) (hp : Level (dir 1 1) P 36) (hq : Level (dir 1 1) Q 54)
    (u : K) (hi : 3+54*p < i+35) (hn : i+72 < 512)
    (he : 36+i ≡ (3+p*54)+1 [MOD 2]) (hl : 36+i ≤ 54*p+8)
    (hi' : j+(1+1*18*p) = 1*i+1*(12-1))
    (hn' : 1*12+(1+1*18*p+256) ≤ 1*512) :
    AtIndex (focus 1 1 12 (center a P))
      (testAt a u*(focus 1 1 18 (center a Q))^p) 12 256 j 0 := by
  have hv := g.vanish hp hq (probe_test a u) hi hn he hl
  rw [map_mul,map_pow] at hv
  exact focus_value hv (by decide) h.tie.ap h.tie.bp h.tie.first h.tie.second
    (probe_zoom a u) hi' hn'

end J2.DoubleSix
