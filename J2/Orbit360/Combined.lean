module

public import J2.Orbit360.SimpleRows
public import J2.Orbit360.Trace
public import J2.Residue.SwitchedDelay

/-! # A second-power trace with no simple terms -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue

variable {K : Type*} [Field K] {P Q R B V H Z T U : Plane K}
    {a b m n i j k l t r N M : ℕ} {c v : K} {w : Weight} {e : ℤ}


variable [CharZero K] {G : Plane K} {z J u γ δ α : K} {f : K[X]}

theorem simple_ratio (tp : Bound (inward 3 2) P (-9)) (tq : Bound (inward 3 2) Q (-12))
    (h₁ : (border P).coeff 3 = 1) (h₂ : (border Q).coeff 4 = 1)
    (hj : localJac 6 8 P Q = MvPolynomial.C J*x K^9) (hn : J ≠ 0)
    (he : (border G).eval 0 = (border H).eval 0)
    (hv : Value (P^2) (G*Q^2) 6 160 5 v) (hu : Value Q (H*P^2) 4 160 5 u) :
    v+2*u = 0 := by
  obtain ⟨L,hL,hr⟩ := weighted_ratio (a := 3) (b := 2) (m := 3) (n := 4) (d := 0) (r := 1)
    hv (by decide) (by decide) tp tq (by simpa using nonpos G 3 2)
    (late_two he) (by decide) (by decide)
  have hu' : Value (Q^1) (H*P^2) (1*4) 160 5 u := by rwa [pow_one]
  obtain ⟨A,hA,hr'⟩ := weighted_ratio (a := 3) (b := 2) (m := 4) (n := 3) (d := 0) (r := 1)
    hu' (by decide) (by decide) tq tp (by simpa using nonpos H 3 2)
    (late_two (c := (border H).eval 0) rfl) (by decide) (by decide)
  rw [pow_one] at hA
  rw [← hr,← hr']
  exact simple_rows (few tp h₁) (few tq h₂) hn
    (by
      simpa using angular_jac (a := 3) (b := 2) (m := 9) (n := 12)
        tp tq (by decide) (by decide) hj) hL hA

theorem simple_scaled (t : Tie P Q 3 4 1 3 2) (ha : α ≠ 0)
    (h₁ : (border P).coeff 3 = α^3) (h₂ : (border Q).coeff 4 = α^4)
    (hj : localJac 6 8 P Q = MvPolynomial.C J*x K^9) (hn : J ≠ 0)
    (he : (border G).eval 0 = (border H).eval 0)
    (hv : Value (P^2) (G*Q^2) 6 160 5 v) (hu : Value Q (H*P^2) 4 160 5 u) :
    v+2*u = 0 := by
  have hu' : Value (Q^1) (H*P^2) 4 160 5 u := by rwa [pow_one]
  have ht := change_power hv (by decide) (pow_ne_zero 3 (inv_ne_zero ha)) (α⁻¹^4)
  have hs := change_power hu' (by decide) (pow_ne_zero 4 (inv_ne_zero ha)) (α⁻¹^3)
  rw [pow_one,pow_one] at hs
  have h := simple_ratio (t.first.C_mul (α⁻¹^3)) (t.second.C_mul (α⁻¹^4)) (J := α⁻¹^3*α⁻¹^4*J)
    (by rw [map_mul,border_C,coeff_C_mul,h₁,← mul_pow,inv_mul_cancel₀ ha,one_pow])
    (by rw [map_mul,border_C,coeff_C_mul,h₂,← mul_pow,inv_mul_cancel₀ ha,one_pow])
    (by rw [localJac_scale,hj,← mul_assoc,← map_mul]) (by positivity) he ht hs
  field_simp at h
  simpa using h

variable [IsAlgClosed K]

theorem simple_pair (h : Octic P Q f J γ δ) (hz : f.rootMultiplicity z = 1)
    (hv : Value (center z (P^2)) (center z (G*Q^2)) 6 160 5 v)
    (hu : Value (center z Q) (center z (G*P^2)) 4 160 5 u) :
    v+2*u = 0 := by
  obtain ⟨U,V,path,h',t⟩ := TwoHundred.single (h.chart hz (by decide))
  have hj : localJac 6 8 (center z P) (center z Q) = MvPolynomial.C J*x K^9 := by
    rw [center,localJac_subst_y]
    rw [show localJac 6 8 P Q = _ from h.equation]
    simp [y]
  rw [map_pow,map_mul,map_pow] at hv
  rw [map_mul,map_pow] at hu
  obtain ⟨F,hF,ht⟩ := carry path hv (by decide)
  obtain ⟨L,hL,hs⟩ := path.switched_weight hu (by decide)
  obtain ⟨ha,hz'⟩ := TwoHundred.simple_top (α := 1)
    (show border P = C 1*f^3 by rw [h.first,map_one,one_mul]) hz
  have hb := (TwoHundred.simple_top (α := 1)
    (show border Q = C 1*f^4 by rw [h.second,map_one,one_mul]) hz).1
  exact simple_scaled t hz' (by rw [path.border_eq.1,ha,one_mul])
    (by rw [path.border_eq.2,hb,one_mul]) (path.keep hj) h.jn (by rw [hF,hL]) ht hs

end J2.Orbit360
