module

public import J2.Orbit360.Mother
public import J2.DoubleSix.Weights
public import J2.DoubleSix.Collect

/-! # Small test polynomials on both sheets -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}


variable [CharZero K] [IsAlgClosed K]
open DoubleSix

theorem Mother.vanish (h : Mother k P Q f J z)
    (hp : Level (dir 1 1) P 54) (hq : Level (dir 1 1) Q 72)
    (hg : WeightTest G d) (hk : 0 < k) (hn : 0 < p) (hi : d+72*q < i+(p*54-1))
    (ht : i+2*(p*54) < 1024) (he : p*54+i ≡ (d+q*72)+1 [MOD 2])
    (hl : p*54+i ≤ 72*q+8)
    (hs : k = 4 → ∀ u : K, u^2 ≠ z^2 → f.rootMultiplicity u = 4 →
      Silent (P^p) (G*Q^q) (p*3) 4 1024 i u) :
    Value (center z (P^p)) (center z (G*Q^q)) (p*3*k) 1024 i 0 := by
  have hm : MonicY P 54 := ⟨hp.axis_of_level (by decide),
    Double.monic_slice (n := 3) (m := 18) (γ := 1) hp h.first h.monic h.degree⟩
  have hw : Bound (dir 1 (↑(1:ℕ))) (G*Q^q) (↑(d+72*q:ℕ)*↑(1:ℕ)) := by
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one,mul_one,mul_comm (↑(72:ℕ):ℤ)]
    exact hg.level.mul (hq.pow q)
  have hw' : Bound (dir 1 (↑(1:ℕ))) (P^p) (↑(p*54:ℕ)*↑(1:ℕ)) := by
    rw [Nat.cast_mul,Nat.cast_one,mul_one]
    exact hp.pow p
  obtain ⟨R,t⟩ := table (γ := 1) (n := d+72*q) (hm.pow p) (by omega) (by decide) hw' hw
  have hz : entry R i (p*54-1) = 0 := by
    by_contra hh
    have := t.numerator _ (MvPolynomial.mem_support_iff.mpr hh)
    rw [wt_dir,idx_left,idx_right] at this
    omega
  have hf : border (P^p) = f^(p*3) := by rw [map_pow,h.first,← pow_mul,mul_comm]
  have hv : PowerSource P (G*Q^q) 54 (72*q) 7 :=
    ⟨Q,72,q,dvd_mul_left _ _,rfl,by simpa using h.source⟩
  have hr := t.forward 1024
  rw [show p*54 = p*3*18 by omega] at hr hz
  refine Cover.orbit_zero (r := p*3) (m := 18) hr hf h.monic h.degree
    ((rootMultiplicity_pos h.monic.ne_zero).mp (by rw [h.fixed]; decide)) (by omega)
    (TwoForty.First.character (h.parityP.pow p))
    (TwoForty.First.character (hg.parity.mul (h.parityQ.pow q)))
    (by decide) (a := 1) (by decide) he hk (by omega)
    h.nz (h.heavy _ rfl) h.heavy ?_ hz
  intro u hu hu'
  obtain ⟨_,_,hh⟩ := h.light
  rcases hh _ hu' with ht'|⟨h₁,h₂,_⟩
  · rintro v ⟨_,_,hr,hb,hh⟩
    by_contra hn'
    have ha := Nat.mul_le_mul_left (p*3) ht'
    have h₁ := hr.rational_weight (Nat.mul_pos (by omega) hu) hb ht (hh.trans_ne hn')
      ((hv.denominator hn).centered u) (by omega)
    have := mul_le_mul_of_nonneg_right (show (↑(p*54:ℕ):ℤ)+i-↑(72*q:ℕ) ≤ 8 by omega)
      (Int.natCast_nonneg (p*3*f.rootMultiplicity u))
    omega
  rw [h₂]
  exact hs h₁ u hu' h₂

end J2.Orbit360
