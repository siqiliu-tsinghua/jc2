module

public import J2.Mother26.Effect
public import J2.GD.Jet.Amplitude

/-! # Reading a weighted moment on the square root of the angle -/

@[expose] public section
noncomputable section
namespace J2.Mother26.Test
open Polynomial Residue GD

variable {K : Type*} [Field K] {P Q : Plane K} {f g k : K[X]} {L u z v α c : K}

def basis (B E : K) (i : ℕ) := W B E * L₂ B E^i

private theorem rows (B E : K) (i : ℕ) :
    border (basis B E i) = C (2*4^i)*X^(2*i+1) ∧
    coeffX (basis B E i) 1 = C (4^i)*X^(2*i)*
      (C (1+4*(i:K))*X^2-C ((1+2*i)*B+i*E)) := by
  have hw : border (W B E) = 2*X := by simp [W,map_ofNat]
  have hw' : coeffX (W B E) 1 = X^2-C B := by
    rw [← border_dx]
    simp [W,x,y,show (2:Plane K) = 1+1 by ring]
  have hl : border (L₂ B E) = 4*X^2 := by
    simp [L₂,hw]
    ring
  have hl' : coeffX (L₂ B E) 1 = 8*X^3-C (4*B+2*E)*X := by
    rw [L₂,coeffX_sub,first_product,first_product,← border_dx (1+x K*y K+x K^2*(D₂ B E-MvPolynomial.C B))]
    rw [← border_dx] at hw'
    simp [pow_two,hw,hw',map_ofNat,x,← border_dx]
    ring
  induction i with
  | zero => simp [basis,hw,hw',map_ofNat]
  | succ i ih =>
    rw [basis,pow_succ,← mul_assoc,← basis,map_mul,first_product,ih.1,ih.2,hl,hl']
    simp only [map_mul,map_add,map_pow,map_ofNat,map_natCast,map_one,Nat.cast_succ]
    constructor <;> ring

def high (z j : K) (i : ℕ) := 4*(-7*(1+z)+i*(14-4*z)-21*j)
def low (T E : K) (i : ℕ) := 21*((1+2*i)*T+i*E)

def score (z T E : K) (k : K[X]) (i : ℕ) (j : K) :=
  4^i*(high z j i*k.coeff (i+7)-low T E i*k.coeff (i+6))

private theorem effect_basis (h : 21*α = 7+4*z) (v B E j : K) (i : ℕ) :
    effect v α j (basis B E i) =
      C (4*4^i)*(C (high z j i)*X^(2*i+2)-C (low (B+2*v) E i)*X^(2*i)) := by
  obtain ⟨hb,hc⟩ := rows B E i
  have he := congrArg (C (R := K)) h
  rw [effect,hb,hc,fieldPoly]
  simp only [high,low,derivative_mul,derivative_C,derivative_ofNat,zero_mul,derivative_pow,derivative_X,
    map_add,map_sub,map_neg,map_mul,map_pow,map_one,map_ofNat,map_natCast,
    Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,Nat.add_sub_cancel] at he ⊢
  linear_combination -4*4^i*(7+4*(i:K[X]))*X^(2*i+2)*he

variable [CharZero K]

private theorem even (h : Terminal 2 3 11 2 27 (border P) (border Q) f g u L)
    (hk : Jet 1 2 12 f k) {i : ℕ} (hi : i ≤ 5) :
    Amplitude (border P) (X^(2*i)*border Q) (u*k.coeff (i+6)) := by
  obtain ⟨v,hv⟩ := Fourteen23.amp (A := border P) (by rw [h.da]; decide) (X^(2*i)*border Q)
  have he := h.amplitude (j := 1) (p := 1) (w := 2*i) (d := i+6) (e := 1)
    (by decide) (by omega) (by omega) rfl (by omega) (by simpa using hv) (hk.lower (by omega))
  rw [he,pow_one,pow_one,show u^3/u^2 = u by field_simp [h.unit]] at hv
  exact hv

theorem measured (h : Terminal 2 3 11 2 27 (border P) (border Q) f g u L)
    (hk : Jet 1 2 12 f k) (hv : Variation P Q z v α c) (B E j : K)
    (i : ℕ) (hi : i ≤ 4) :
    Measured P Q u v α j (basis B E i) (score z (B+2*v) E k i j) := by
  have h₁ := even h hk (show i+1 ≤ 5 by omega)
  have h₀ := even h hk (show i ≤ 5 by omega)
  have ht := ((h₁.scale (high z j i)).sub (h₀.scale (low (B+2*v) E i))).scale (4*4^i)
  rw [show 2*(i+1) = 2*i+2 by omega,show i+1+6 = i+7 by omega] at ht
  rw [Measured,effect_basis hv.link,mul_assoc,sub_mul,mul_assoc,mul_assoc]
  unfold score
  convert ht using 1
  ring

end J2.Mother26.Test
