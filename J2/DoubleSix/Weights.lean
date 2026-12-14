module

public import J2.DoubleSix.Mother
public import J2.TwoForty.Triple.Balance

/-! # Parity and degree force the test coefficients to vanish on a single sheet -/

@[expose] public section
noncomputable section
namespace J2.DoubleSix
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}

/-- Both test polynomials are homogeneous modulo two and have small total degree. -/
structure WeightTest (G : Plane K) (d : ℕ) : Prop where
  level : Bound (dir 1 1) G d
  parity : Congruent G 2 d

namespace WeightTest
theorem sub (h : WeightTest P d) (g : WeightTest Q k)
    (hl : k ≤ d) (he : k ≡ d [MOD 2]) : WeightTest (P-Q) d := by
  refine ⟨h.level.sub (g.level.mono (by omega)),?_⟩
  intro w hw
  rcases Finset.mem_union.mp (MvPolynomial.support_sub _ P Q hw) with hp|hq
  · exact h.parity w hp
  exact (g.parity w hq).trans he

theorem mul (h : WeightTest P d) (g : WeightTest Q k) : WeightTest (P*Q) (d+k) :=
  ⟨by rw [Nat.cast_add]; exact h.level.mul g.level,h.parity.mul g.parity⟩

theorem sqr (h : WeightTest P 1) : WeightTest (P^2) 2 := by
  rw [sq]
  exact h.mul h

theorem const (z : K) : WeightTest (MvPolynomial.C z) 0 :=
  ⟨bound_C _ _,congruent_C _ _⟩

theorem X : WeightTest (x K) 1 := ⟨bound_x _ _,congruent_X _ _ _⟩
theorem Y : WeightTest (y K) 1 := ⟨bound_y _ _,congruent_X _ _ _⟩

end WeightTest

variable [CharZero K] [IsAlgClosed K]

theorem Mother.vanish (h : Mother P Q f J z)
    (hp : Level (dir 1 1) P 36) (hq : Level (dir 1 1) Q 54)
    (hg : WeightTest G d) (hi : d+54*p < i+35) (hn : i+72 < 512)
    (he : 36+i ≡ (d+p*54)+1 [MOD 2]) (hl : 36+i ≤ 54*p+8) :
    Value (center z P) (center z (G*Q^p)) 12 512 i 0 := by
  have hm : MonicY P 36 := ⟨hp.axis_of_level (by decide),
    Double.monic_slice (n := 2) (m := 18) (γ := 1) hp h.first h.monic h.degree⟩
  have hw : Bound (dir 1 (↑(1:ℕ))) (G*Q^p) (↑(d+54*p:ℕ)*↑(1:ℕ)) := by
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one,mul_one,mul_comm (↑(54:ℕ):ℤ)]
    exact hg.level.mul (hq.pow p)
  obtain ⟨R,t⟩ := table (γ := 1) (n := d+54*p) hm (by decide) (by decide) hp hw
  have hz : entry R i 35 = 0 := by
    by_contra hh
    have := t.numerator _ (MvPolynomial.mem_support_iff.mpr hh)
    rw [wt_dir,idx_left,idx_right] at this
    omega
  have hv : PowerSource P (G*Q^p) 36 (54*p) 7 :=
    ⟨Q,54,p,dvd_mul_left _ _,rfl,by simpa using h.source⟩
  refine Cover.orbit_zero (r := 2) (m := 18) (t.forward 512) h.first h.monic h.degree
    ((rootMultiplicity_pos h.monic.ne_zero).mp (by rw [h.fixed]; decide)) (by decide)
    (TwoForty.First.character h.parityP)
    (TwoForty.First.character (hg.parity.mul (h.parityQ.pow p)))
    (by decide) (a := 1) (by decide) he (k := 6) (by decide) (by omega)
    h.nz (h.heavy _ rfl) h.heavy ?_ hz
  intro y hy hy' v
  rintro ⟨_,_,hr,hb,hh⟩
  by_contra hn'
  have := h.light y hy'
  have h₁ := hr.power_weight (by omega) hb hn (hh.trans_ne hn') (hv.centered y) (by omega)
  have := mul_le_mul_of_nonneg_right (show (↑(36:ℕ):ℤ)+i-↑(54*p:ℕ) ≤ 8 by omega)
    (Int.natCast_nonneg (2*f.rootMultiplicity y))
  omega

end J2.DoubleSix
