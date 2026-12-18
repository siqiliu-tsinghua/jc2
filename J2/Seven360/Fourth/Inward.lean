module

public import J2.Seven360.Fourth.Pairing
public import J2.Seven360.Fourth.Sampled

/-! # The contribution of the central piece after a change of scale -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Fourth

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}

variable {α β u v c e : K}


open Cluster FourClusters
omit [CharZero K] [IsAlgClosed K]

theorem InnerMap.lower (t : InnerMap P Q U V α β) :
    MvPolynomial.C α*focus 1 1 40 P = U ∧
      zoom 1 1 Q = x K^60*(MvPolynomial.C β⁻¹*V) := by
  have hp : Bound (inward 1 1) P (-↑(40:ℕ)) := t.left
  have h₁ := t.first
  rw [zoom_eq hp,mul_left_comm] at h₁
  refine ⟨mul_left_cancel₀ (pow_ne_zero 40 (show x K ≠ 0 from MvPolynomial.X_ne_zero _)) h₁,?_⟩
  rw [mul_left_comm,← t.second,← mul_assoc,← map_mul,inv_mul_cancel₀ t.unit',map_one,one_mul]

theorem InnerMap.pull (t : InnerMap P Q U V α β) (hw : zoom 1 1 W = x K^j*H)
    (hi : j ≤ 16) (hv : Value P (W*Q) 40 400 (21+j+i) a) :
    AtIndex U (H*V) 40 100 i (β/α*a) := by
  obtain ⟨h₁,h₂⟩ := t.lower
  have hh : zoom 1 1 (W*Q) = x K^(j+60)*(H*(MvPolynomial.C β⁻¹*V)) := by
    rw [map_mul,hw,h₂,pow_add,mul_mul_mul_comm]
  have h' := (hv.zoom_to (by decide) (by decide : 0 < 1) (by decide : 0 < 1)
    t.left hh (j := i) (by omega) (M := 100) (by omega)).scale t.unit β
  rwa [h₁,mul_left_comm (MvPolynomial.C β),← mul_assoc (MvPolynomial.C β),← map_mul,
    mul_inv_cancel₀ t.unit',map_one,one_mul] at h'

theorem combined (t : InnerMap P Q U V α β) (s : Satellite P Q A)
    (p : Sampled P Q A B D) (hw : zoom 1 1 W = x K^j*H)
    (hi : j+i ≤ 16) (hv : AtIndex P (W*Q) 48 400 (25+j+i) 0) :
    AtIndex U (H*V) 40 100 (4+i)
      ((X^5*(atCurve A W*(C (-(β/α))*B)+atCurve (A+X^6) W*(C (-(β/α))*D))).coeff (j+i)) := by
  obtain ⟨a,b,h₁,h₂,h₃⟩ := s.split (by omega) hv
  have hb := p (by omega) h₂
  rw [show 25+j+i = 21+j+(4+i) by omega] at h₁
  rw [show 25+j+i = j+i+25 by omega,show 30 = 25+5 from rfl,pow_add,mul_assoc,
    coeff_X_pow_mul'] at hb
  rw [ite_eq_left (by omega),Nat.add_sub_cancel] at hb
  have he : a = -b := eq_neg_of_add_eq_zero_left h₃.symm
  rw [show X^5*(atCurve A W*(C (-(β/α))*B)+atCurve (A+X^6) W*(C (-(β/α))*D)) =
    C (-(β/α))*(X^5*(atCurve A W*B+atCurve (A+X^6) W*D)) by ring,coeff_C_mul,← hb,
    neg_mul,← mul_neg,← he]
  exact t.pull hw (by omega) h₁

end Fourth

end J2.Seven360
