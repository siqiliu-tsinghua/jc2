module

public import J2.TwoForty.Twelfth
public import J2.Residue.NextAmplitude
public import J2.Residue.ReadZoom
public import J2.Quintic.Shift

/-! # The angular variation for a cubic test at an elevenfold point -/

@[expose] public section
noncomputable section
namespace J2.Eleven372
open Polynomial Poles Residue
open scoped Classical

open TwoTwentyEight

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H T U V W : Plane K} {z w a b J u L v t : K} {f g M F A B G : K[X]}
    {i j k d n : ℕ}

variable {p q : K[X]} {s c r : K}

omit [CharZero K] [IsAlgClosed K] in
theorem variation (he : 3*A*derivative B-4*derivative A*B = C L)
    (ha : 2 ≤ A.natDegree)
    (hk : 4*B*p-3*A*q = C t*X^2+C c*A^2)
    (hp : C L*p = -C t*(X^2*derivative A-X*A))
    (hw : Amplitude A (X^4*B) w)
    (hv : Amplitude (A^2)
      (A*(X^3*C (s^3)*q+3*X^4*C (s^2)*B)-p*(X^3*C (s^3)*B)) v) :
    3*L*v = (16*s^3*t+9*L*s^2)*w := by
  have hs := (hv.scale (3*L)).sub ((Amplitude.deriv ha (X^5*B)).scale (-3*s^3*t))
  have hh : Amplitude (A^2) (C (16*s^3*t+9*L*s^2)*(A*(X^4*B))) (3*L*v- -3*s^3*t*0) := by
    apply hs.congr
    refine ⟨C c*C L*X^3*C (s^3),?_⟩
    simp only [map_mul,map_neg,map_add,map_ofNat,derivative_mul,derivative_pow,derivative_X]
    norm_num
    simp only [map_ofNat]
    linear_combination C L*X^3*C s^3*hk - X^3*B*C s^3*hp - C t*X^5*C s^3*he
  simpa only [mul_zero,sub_zero] using hh.unique (hw.extend.scale _)

omit [CharZero K] [IsAlgClosed K] in
theorem test_rows (s : K) (Q : Plane K) :
    border (y K^3*(x K*y K+MvPolynomial.C s)^3*Q) = X^3*C (s^3)*border Q ∧
    coeffX (y K^3*(x K*y K+MvPolynomial.C s)^3*Q) 1 =
      X^3*C (s^3)*coeffX Q 1+3*X^4*C (s^2)*border Q := by
  have hy : coeffX (y K) 1 = 0 := by
    rw [← vertical_X,coeffX_vertical];simp
  have hx : coeffX (x K) 1 = 1 := by
    simpa using coeffX_x_vertical (1:K[X]) 1 1
  have hs : coeffX (MvPolynomial.C s) 1 = 0 := by
    rw [← vertical_C,coeffX_vertical];simp
  simp only [show (3:ℕ) = 2+1 by rfl,pow_succ,pow_zero,one_mul,first_product,coeffX_add,
    map_mul,map_add,border_x,border_y,border_C,hx,hy,hs]
  constructor <;> ring

omit [CharZero K] [IsAlgClosed K] in
theorem test_amplitude (hp : Bound (inward 1 4) P (-33))
    (hq : Bound (inward 1 4) Q (-44))
    (hv : Value P (y K^3*(y K+MvPolynomial.C s)^3*Q) 33 40 4 v)
    (ha : A = border (stretch 33 P)) (hb : B = border (stretch 44 Q))
    (hd : A.natDegree = 33) :
    Amplitude (A^2)
      (A*(X^3*C (s^3)*coeffX (stretch 44 Q) 1+3*X^4*C (s^2)*B)-
        coeffX (stretch 33 P) 1*(X^3*C (s^3)*B)) v := by
  subst A B
  have hg : zoom 1 4 (y K^3*(y K+MvPolynomial.C s)^3*Q) =
      x K^47*(y K^3*(x K*y K+MvPolynomial.C s)^3*stretch 44 Q) := by
    rw [map_mul,map_mul,map_pow,map_pow,map_add,zoom_eq (m := 44) hq]
    simp only [zoom,subst_y,subst_C,pow_one,stretch]
    ring_nf
  have hr : AtIndex (stretch 33 P)
      (y K^3*(x K*y K+MvPolynomial.C s)^3*stretch 44 Q) 33 2 1 v :=
    hv.zoom_to (by decide) (by decide : 0 < 1) (by decide : 0 < 4) hp hg rfl (by decide)
  have hu := hr.amplitude (by decide) (by decide) hd (.inl rfl) (by intro he; omega)
  rwa [(test_rows ..).1,(test_rows ..).2] at hu

omit [CharZero K] [IsAlgClosed K] in
theorem read_top (hp : Bound (inward 1 4) P (-33)) (hf : border P = (X^11*g)^3) :
    (coeffX (stretch 33 P) 1).coeff 34 = 3*g.eval 0^2*g.coeff 1 := by
  rw [next_row (m := 33) hp,
    show 1+33 = 4*0+1*34 from rfl,entry_zoom _ (by decide : 0 < 4),
    entry,← border_coeff,hf,mul_pow,← pow_mul,coeff_X_pow_mul _ (11*3) 1]
  have hh := congrArg (fun p => (p : Polynomial K).eval 0) (derivative_pow g 3)
  rw [← coeff_zero_eq_eval_zero,coeff_derivative] at hh
  simpa [eval_mul,eval_pow,← coeff_zero_eq_eval_zero,coeff_derivative] using hh

omit [CharZero K] [IsAlgClosed K] in
theorem read_parameter (hp : C L*p = -C t*(X^2*derivative A-X*A))
    (ha : A.coeff 33 = u^3) (hu : u ≠ 0) (hc : p.coeff 34 = 3*u^2*r) :
    3*L*r = -32*t*u := by
  have hh := congrArg (fun D => coeff D 34) hp
  simp only [coeff_C_mul,neg_mul,coeff_neg,coeff_sub,coeff_X_pow_mul',coeff_X_mul,
    ite_eq_left (by decide : 2 ≤ 34),coeff_derivative,hc] at hh
  norm_num [ha] at hh
  apply mul_left_cancel₀ (pow_ne_zero 2 hu)
  linear_combination hh

end J2.Eleven372
