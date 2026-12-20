module

public import J2.Poles.JetGap
public import J2.FiveOrbit.Weight

/-! # A prescribed power of the local parameter in a switched moment -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue GD

universe u
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} {A B f g R : K[X]} {J : K} {r s k a b D c δ p n m w i N q d e t : ℕ}

theorem GD.Terminal.weighted_swapped (h : Terminal r s k b q A B f g 1 J)
    (test : JetNonzero.{u} p s r m n e d)
    (hm : r*k < (m+1)*b) (hn : s*k < (n+1)*b) (hq : m+n = q)
    (hs : 0 < s) (hp : Nat.Prime p) (hb : max (s*m) (r*n) < p)
    (hr : r < p) (ht : d+1 ≤ p) (hd : 0 < d) (hi : d < q)
    (he : r*t = s+e) (hw : s*k+b*d = w+t*(r*k)+1)
    (hR : R.degree < ↑(s*k:ℕ)) (hdiv : B ∣ X^w*A^t-R) :
    R.coeff (s*k-1) ≠ 0 := by
  obtain ⟨l,hl,hl'⟩ := jet_truncate e h.rp (Nat.succ_pos d) h.jet.base
  have hv := h.jet_nonzero hm hn hq (hd.trans hi) hs hp hb hr ht hl hl' test
  have hpow : (A^t).natDegree = t*(r*k) := by rw [natDegree_pow,h.da]
  have hmul : (X^w*A^t).natDegree = w+t*(r*k) := by
    rw [natDegree_X_pow_mul,hpow,add_comm]
    intro hz
    rw [hz,natDegree_zero] at hpow
    have : 0 < t := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at he; omega)
    exact (Nat.mul_pos this (Nat.mul_pos h.rp h.kp)).ne hpow
  have hj := (h.jet.lower hi).inverse_quotient (p:=t) (j:=1) hl (by simpa using he)
  rw [pow_one] at hj
  have hval := h.large.residue_coeff ((h.small.pow h.da.le t).shift hpow.le w)
    h.db hmul (Nat.mul_pos hs h.kp) hw h.bp hd hR hdiv hj
  simpa only [← hval,one_pow,one_mul] using hv

theorem Chart.weighted_swapped (h : Chart P Q r s D c k) (tie : Tie P Q r s k a b)
    (test : JetNonzero.{u} p s r m n e d)
    (hδ : b*D = a*k+δ) (hpos : 0 < δ) (he : b*((r+s)*D-c)+a = a*(r*k+s*k))
    (hr : 0 < r) (hs : 0 < s) (hk : 0 < k)
    (hq : b*(m+n)+1 = r*k+s*k) (hm : r*k < (m+1)*b) (hn : s*k < (n+1)*b)
    (hd : 0 < d) (hl : d < m+n) (h₁ : r*t = s+e) (h₂ : s*k+b*d = w+t*(r*k)+1)
    (h₃ : Nat.Prime p) (h₄ : max (s*m) (r*n) < p) (h₅ : r < p) (h₆ : d+1 ≤ p)
    (hi : b*i+a*(s*k-1) = a*(w+t*(r*k))) (hN : a*(s*k)+(a*(w+t*(r*k))+1) ≤ b*N)
    (hv : Value Q (y K^w*P^t) (s*k) N i 0) : False := by
  obtain ⟨J,hJ,he'⟩ := h.monic_end tie hδ hpos he hr hs hk
  obtain ⟨f,g,hf⟩ := he'.compress hJ hr hk tie.bp hq
  have ha : (initialCol P a b (r*k)).natDegree = r*k := h.first.column_degree tie.ap tie.bp tie.first
  have hb : (initialCol Q a b (s*k)).natDegree = s*k := h.second.column_degree tie.ap tie.bp tie.second
  obtain ⟨R,hR,hc,hdiv⟩ := hv.leading (Nat.mul_pos hs hk) tie.ap tie.bp tie.second
    (tie.first.ypow_mul w t) hi hN hb
  rw [zero_mul] at hc
  rw [tie.first.initial_ypow_mul] at hdiv
  have hA : initialCol P a b (r*k) ≠ 0 := by
    intro e
    rw [e,natDegree_zero] at ha
    exact (Nat.mul_pos hr hk).ne ha
  have hB : initialCol Q a b (s*k) ≠ 0 := by
    intro e
    rw [e,natDegree_zero] at hb
    exact (Nat.mul_pos hs hk).ne hb
  obtain ⟨T,hT,ht,hU⟩ := GD.unit_remainder hB (mul_ne_zero (pow_ne_zero w X_ne_zero) (pow_ne_zero _ hA))
    hR hc hdiv
  have hu (F : K[X]) : unitLeading (X^w*F^t) = X^w*unitLeading F^t := by
    rw [unitLeading,unitLeading,leadingCoeff_mul,(monic_X_pow w).leadingCoeff,one_mul,
      leadingCoeff_pow,← inv_pow,map_pow,mul_pow]
    ring
  rw [hu] at hU
  exact hf.weighted_swapped test hm hn rfl hs h₃ h₄ h₅ h₆ hd hl h₁ h₂ hT hU ht

end J2
