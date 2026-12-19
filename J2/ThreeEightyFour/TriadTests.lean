module

public import J2.ThreeEightyFour.TriadSmooth

/-! # The linear and cubic terms tested by vertical differentiation -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Triad
open Polynomial GD Poles Residue LightJet

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S U V T : Plane K} {A B f g : K[X]} {i j k n m : ℕ} {z w J a b c d u v : K}

open MvPolynomial (pderiv)
namespace Smooth
variable {D : Plane K}
omit [IsAlgClosed K]

section
omit [CharZero K]

theorem linear_test (ha : Smooth D P) (hb : Smooth D Q) (hw : pderiv 1 R = D^2)
    (hd : D ≠ 0) (hh : Smooth D (P*R+Q*R^3)) :
    D ∣ P+3*Q*R^2 := by
  obtain ⟨S,hs⟩ := ha.one
  obtain ⟨T,ht⟩ := hb.one
  obtain ⟨U,hu⟩ := hh.one
  refine ⟨U-S*R-T*R^3,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  simp [hw,hs,ht,smul_eq_mul] at hu
  linear_combination hu

theorem cubic_test (ha : Smooth D P) (hb : Smooth D Q) (hw : pderiv 1 R = D^2)
    (hd : D ≠ 0) (h₀ : pderiv 1 D = 0) (hh : Smooth D (P*R+Q*R^3))
    (hs : pderiv 1 P = D^3*S) (ht : pderiv 1 Q = D^3*T) :
    D^2 ∣ 6*Q*R+D*(2*S+6*T*R^2) := by
  obtain ⟨U,hu⟩ := ha.two
  obtain ⟨V,hv⟩ := hb.two
  obtain ⟨L,hl⟩ := hh.two
  refine ⟨L-U*R-V*R^3,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 4 hd)
  have hc : pderiv 1 (3:Plane K) = 0 := by
    rw [show (3:Plane K) = 1+1+1 by norm_num]; simp
  simp only [map_add,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_pow,hw,hu,hv] at hl
  simp [hs,ht,h₀,hc] at hl
  linear_combination hl

theorem small_term (ha : Smooth D P) (hb : Smooth D Q) (hw : pderiv 1 R = D^2)
    (hd : D ≠ 0) (hh : Smooth D (P*R+Q*R^3)) (hs : D ∣ Q ∨ D ∣ R) : D ∣ P := by
  have ht := linear_test ha hb hw hd hh
  have h : D ∣ 3*Q*R^2 := by
    rcases hs with h|h
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
    exact dvd_mul_of_dvd_right (h.pow (by decide)) _
  exact (dvd_add_left h).mp ht

end

theorem double (ha : Smooth D P) (hb : Smooth D Q) (hw : pderiv 1 R = D^2)
    (hd : D ≠ 0) (h₀ : pderiv 1 D = 0) (hh : Smooth D (P*R+Q*R^3))
    (hu : IsCoprime D Q) (hv : D ∣ P → P = 0) : D^2 ∣ R := by
  obtain ⟨S,hs⟩ := ha.one
  obtain ⟨T,ht⟩ := hb.one
  have he := cubic_test ha hb hw hd h₀ hh hs ht
  have h6 : IsCoprime D (6*Q) := by
    have h : IsCoprime D 6 := by simpa only [map_ofNat] using cp_scalar D (by norm_num : (6:K) ≠ 0)
    exact h.mul_right hu
  have hr : D ∣ R := by
    apply h6.dvd_of_dvd_mul_left
    exact (dvd_add_left (dvd_mul_right _ _)).mp
      ((dvd_pow_self D (by decide : 2 ≠ 0)).trans he)
  have hp := hv (small_term ha hb hw hd hh (.inr hr))
  rw [hp,map_zero] at hs
  have hz := (mul_eq_zero.mp hs.symm).resolve_left (pow_ne_zero _ hd)
  rw [hz,mul_zero,zero_add] at he
  apply h6.pow_left.dvd_of_dvd_mul_left
  exact (dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hr 2) _) _)).mp he

end Smooth

end J2.ThreeEightyFour.Triad
