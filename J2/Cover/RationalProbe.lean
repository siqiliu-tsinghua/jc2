module

public import J2.Cover.OnAxis
public import J2.Cover.Probe

/-! # Leading coefficients with rational probes regular at the axis -/

@[expose] public section
noncomputable section
namespace J2.Cover
open MvPolynomial TwoRoots

variable {K : Type*} [Field K] {P U V : Plane K} {f g : RatPlane K} {a b : K}
    {w : Weight} {d n : ℤ} {i j : ℕ} {p : Polynomial K}

def readRat (w : Weight) (P : Plane K) (f g : RatPlane K) :=
  atPair (base K) (embed K (x K)^(-w 0)*f) (embed K (x K)^(-w 1)*g) P

theorem OnAxis.probe (hp : Bound w P d) (hf : OnAxis f (border U)) (hg : OnAxis g (border V)) :
    OnAxis (embed K (x K)^d * readRat w P f g) (border (probe w d P U V)) := by
  conv_lhs => rw [readRat,P.as_sum,map_sum,Finset.mul_sum]
  rw [Cover.probe,map_sum]
  apply OnAxis.sum
  intro m hm
  have hx := sx_ne K
  have he : embed K (x K)^(d-wt w m).toNat =
      embed K (x K)^d*((embed K (x K)^(-w 0))^(m 0)*(embed K (x K)^(-w 1))^(m 1)) := by
    rw [← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr (hp m hm)),
      ← zpow_natCast _ (m 0),← zpow_natCast _ (m 1),← zpow_mul,← zpow_mul,
      ← zpow_add₀ hx,← zpow_add₀ hx]
    congr 1
    rw [wt_pair]
    ring
  rw [monomial_pair,map_mul,map_mul,map_pow,map_pow,at_C,at_x,at_y,mul_pow,mul_pow,
    map_mul,map_pow,map_mul,map_mul,map_pow,map_pow,border_C]
  have hh := (OnAxis.xzero.pow (d-wt w m).toNat).mul
    (((OnAxis.coeff (P.coeff m)).mul (hf.pow (m 0))).mul (hg.pow (m 1)))
  rw [he] at hh
  rw [border_x]
  convert hh using 1
  ring

theorem OnAxis.leading (hp : Bound w P d) (hw : w 0 ≠ 0)
    (hf : OnAxis f (Polynomial.C a)) (hg : OnAxis g (Polynomial.C b*Polynomial.X))
    (he : OnAxis (embed K (x K)^d*readRat w P f g) p)
    (hm : wt w (idx i j) = d) : p.coeff j = entry P i j*a^i*b^j := by
  have h₁ := border_C a
  have h₂ : border (C b*y K) = Polynomial.C b*Polynomial.X := by rw [map_mul,border_C,border_y]
  rw [he.unique (OnAxis.probe hp (by rwa [h₁]) (by rwa [h₂]) (U := C a) (V := C b*y K))]
  exact probe_coeff hp hw h₁ h₂ hm

theorem OnAxis.bound (hw : w 0 ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hf : OnAxis f (Polynomial.C a)) (hg : OnAxis g (Polynomial.C b*Polynomial.X))
    (he : OnAxis (embed K (x K)^n*readRat w P f g) p) : Bound w P n := by
  by_cases hz : P = 0
  · rw [hz]; exact bound_zero _ _
  obtain ⟨d,ht⟩ := top_exists w hz
  apply ht.bound.mono
  by_contra! hn
  obtain ⟨m,hm,hd⟩ := ht.realized
  have hh := (OnAxis.xzero.pow (d-n).toNat).mul he
  rw [zero_pow (by omega : (d-n).toNat ≠ 0),zero_mul,← zpow_natCast,
    Int.toNat_of_nonneg (by omega : 0 ≤ d-n),← mul_assoc,← zpow_add₀ (sx_ne K),sub_add_cancel] at hh
  have hc := OnAxis.leading ht.bound hw hf hg hh
    (show wt w (idx (m 0) (m 1)) = d by rw [idx_eta,hd])
  rw [Polynomial.coeff_zero,entry,idx_eta] at hc
  exact mul_ne_zero (mul_ne_zero (mem_support_iff.mp hm) (pow_ne_zero _ ha))
    (pow_ne_zero _ hb) hc.symm

end J2.Cover
