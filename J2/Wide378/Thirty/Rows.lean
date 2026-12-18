module

public import J2.Wide378.Thirty.Det
public import J2.Wide378.Thirty.Tests
public import J2.GD.Jet.Amplitude
public import J2.Fourteen23.Translation

/-! # The leading residues impose a quadratic recurrence -/

@[expose] public section
noncomputable section
namespace J2.Wide378.Thirty
open Polynomial Poles Residue
open scoped Classical

namespace Tests
open GD
open Mother26.Test (W L₂ gamma eta Quotient D₂)

variable {K : Type*} [Field K] {P Q T : Plane K} {f g k : K[X]} {L u B E : K}

private theorem row (hq : Quotient B E T) (p : ℕ) :
    border (test B E T p)*border Q =
      C (4^(p+1))*(C 16*(X^(2*(p+3))*border Q) +
        C (4*gamma B E)*(X^(2*(p+2))*border Q) +
        C (eta B E)*(X^(2*(p+1))*border Q)) := by
  have hw : border (W B E) = 2*X := by simp [W,map_ofNat]
  have hl : border (L₂ B E) = 4*X^2 := by
    simp [L₂,hw]
    ring
  have ht := congrArg border hq
  simp only [map_add,map_mul,map_pow,border_C,hl] at ht
  rw [show border (D₂ B E) = 1 by simp [D₂],one_mul] at ht
  simp only [test,map_mul,map_pow,map_ofNat,hw,hl,ht,mul_pow]
  ring

variable [CharZero K]

private theorem even (h : Terminal 2 3 11 2 27 (border P) (border Q) f g u L)
    (hk : Jet 1 2 12 f k) {i : ℕ} (hi : i ≤ 5) :
    Amplitude (border P) (X^(2*i)*border Q) (u*k.coeff (i+6)) := by
  obtain ⟨v,hv⟩ := Fourteen23.amp (A := border P) (by rw [h.da]; decide) (X^(2*i)*border Q)
  have he := h.amplitude (j := 1) (p := 1) (w := 2*i) (d := i+6) (e := 1)
    (by decide) (by omega) (by omega) rfl (by omega) (by simpa using hv) (hk.lower (by omega))
  rw [he,pow_one,pow_one,show u^3/u^2 = u by field_simp [h.unit]] at hv
  exact hv

private theorem recurrence (hp : Probes B E T P Q)
    (h : Terminal 2 3 11 2 27 (border P) (border Q) f g u L)
    (hk : Jet 1 2 12 f k) (p : ℕ) (hi : p ≤ 2) :
    16*k.coeff (p+9)+4*gamma B E*k.coeff (p+8)+eta B E*k.coeff (p+7) = 0 := by
  obtain ⟨A,hA,h₀,hd⟩ := (hp.read p hi).read_zero (by decide) (by decide) h.da
  have hz : Amplitude (border P) (border (test B E T p)*border Q) 0 := by
    rw [map_mul] at hd
    refine ⟨A,?_,by rw [h.da,h₀,zero_mul,zero_mul],hd⟩
    rw [h.da]
    by_cases hn : A = 0
    · rw [hn,natDegree_zero]
      decide
    exact (natDegree_lt_iff_degree_lt hn).mpr hA
  rw [row hp.quotient] at hz
  have h₁ := (even h hk (show p+3 ≤ 5 by omega)).scale 16
  have h₂ := (even h hk (show p+2 ≤ 5 by omega)).scale (4*gamma B E)
  have h₃ := (even h hk (show p+1 ≤ 5 by omega)).scale (eta B E)
  have hu := ((((h₁.add h₂).add h₃).scale (4^(p+1))).unique hz)
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (p+1) (show (4:K) ≠ 0 by norm_num)) h.unit)
  rw [mul_zero,← hu]
  ring

theorem Probes.vanishing (hp : Probes B E T P Q)
    (h : Terminal 2 3 11 2 27 (border P) (border Q) f g u L)
    (hk : Jet 1 2 12 f k) :
    det (k.coeff 7) (k.coeff 8) (k.coeff 9) (k.coeff 10) (k.coeff 11) = 0 :=
  det_zero (recurrence hp h hk 0 (by decide)) (recurrence hp h hk 1 (by decide))
    (recurrence hp h hk 2 (by decide))

end Tests

end J2.Wide378.Thirty
