module

public import J2.Poles.JetGap

/-! # A terminal jet tested by a monomial of arbitrary degree -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial GD Residue

universe u
variable {K : Type u} [Field K] [CharZero K] {P Q : Plane K} {R : K[X]}
    {r s k a b D c δ m n p d e : ℕ}

theorem Chart.weighted_jet_gap {v : K} {w : ℕ} [IsAlgClosed K] (h : Chart P Q r s D c k) (t : Tie P Q r s k a b)
    (test : JetNonzero.{u} p s r m n e d)
    (hδ : b*D = a*k+δ) (hp : 0 < δ) (he : b*((r+s)*D-c)+a = a*(r*k+s*k))
    (hr : 0 < r) (hs : 0 < s) (hk : 0 < k)
    (hq : b*(m+n)+1 = r*k+s*k) (hm : r*k < (m+1)*b) (hn : s*k < (n+1)*b)
    (hd : 0 < d) (hl : d < m+n) (h₁ : s = r+e) (h₂ : r*k+b*d = w+s*k+1)
    (h₃ : Nat.Prime p) (h₄ : max (s*m) (r*n) < p) (h₅ : r < p) (h₆ : d+1 ≤ p)
    (hv : v ≠ 0) (hR : R.degree < ↑(r*k:ℕ)) (hc : R.coeff (r*k-1) = 0)
    (hdiv : initialCol P a b (r*k) ∣ C v * X^w * initialCol Q a b (s*k) - R) : False := by
  obtain ⟨J,hJ,he'⟩ := h.monic_end t hδ hp he hr hs hk
  obtain ⟨f,g,hf⟩ := he'.compress hJ hr hk t.bp hq
  obtain ⟨l,hl',hd'⟩ := jet_truncate e hr (Nat.succ_pos d) hf.jet.base
  have hh := hf.jet_nonzero hm hn rfl (hd.trans hl) hs h₃ h₄ h₅ h₆ hl' hd' test
  have ha : (initialCol P a b (r*k)).natDegree = r*k := h.first.column_degree t.ap t.bp t.first
  have hb : (initialCol Q a b (s*k)).natDegree = s*k := h.second.column_degree t.ap t.bp t.second
  have hn : initialCol Q a b (s*k) ≠ 0 := by
    intro hz
    rw [hz,natDegree_zero] at hb
    exact (Nat.mul_pos hs hk).ne hb
  obtain ⟨T,hT,ht,hU⟩ := GD.unit_remainder
    (by intro hz; rw [hz,natDegree_zero] at ha; exact (Nat.mul_pos hr hk).ne ha)
    (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hv) (pow_ne_zero w X_ne_zero)) hn) hR hc hdiv
  have hu : ∀ Y : K[X], unitLeading (C v * X^w * Y) = X^w * unitLeading Y := by
    intro Y
    rw [unitLeading,unitLeading,leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,
      leadingCoeff_X_pow,mul_one,mul_inv_rev,map_mul]
    have heq : C v * C v⁻¹ = (1 : K[X]) := by rw [← map_mul,mul_inv_cancel₀ hv,map_one]
    linear_combination X^w * Y * C Y.leadingCoeff⁻¹ * heq
  rw [hu] at hU
  have hx := hf.coefficient (j := 1) (p := 1) (w := w) (v := 0) (R := T)
    (by decide) hd hl (by simpa) (by simpa) (by simpa) (by simpa) (by simpa) hl'
  simp [hh] at hx

end J2
