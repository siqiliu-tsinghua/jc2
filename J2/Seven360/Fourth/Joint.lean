module

public import J2.Seven360.Fourth.Initial

/-! # Joint observations at all weights of total order at most sixteen -/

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


open FourClusters

def Joint (P Q Z : Plane K) (z : K) (A B D : K[X]) : Prop :=
  ∀ {W H : Plane K} {i j : ℕ}, i ≤ 3 → j+i ≤ 16 → zoom 1 1 W = x K^j*H →
    AtIndex P (W*Q) 48 400 (25+j+i) 0 →
    measure Z z H (4+i) =
      (X^5*(atCurve A W*B+atCurve (A+X^6) W*D)).coeff (j+i)

theorem joint (t : InnerMap P Q U V α β) (s : Satellite P Q A) (p : Exterior P Q)
    (h : Sites 20 U V f J {z,-z} M) (hz : z ≠ -z) (c : Grid U V Z {z,-z}) :
    ∃ B D, Joint P Q Z z A B D := by
  obtain ⟨B,D,d⟩ := s.sampled p.monic
  refine ⟨C (-(β/α))*B,C (-(β/α))*D,?_⟩
  intro W H i j hi hl hw hv
  exact capture h hz c (by omega) (combined t s d hw hl hv)

omit [IsAlgClosed K] in
theorem Joint.regular (g : Joint P Q Z z A B D) (t : Exterior P Q)
    (hp : Bound (dir 1 1) P 48) : Regular Z z A B D := by
  intro i hi hi' j hj
  have h := g hi' hj (H := y K^j) (by simp [zoom,mul_pow]) (t.silent hp hi j)
  rw [h,map_pow,map_pow,atCurve_y,atCurve_y,Diagonal.contribution]
  rw [show X^5 = (X:K[X])^i*X^(5-i) by rw [← pow_add,Nat.add_sub_of_le (by omega)],
    mul_assoc,coeff_X_pow_mul]

omit [CharZero K] [IsAlgClosed K] in
theorem Joint.small (g : Joint P Q Z z A B D)
    (hw : zoom 1 1 W = x K^j*H) (hj : j < 5)
    (hv : AtIndex P (W*Q) 48 400 (25+j) 0) :
    measure Z z H 4 = 0 := by
  rw [g (i := 0) (by decide) (by omega) hw hv,coeff_X_pow_mul',ite_eq_right (by omega)]

omit [CharZero K] [IsAlgClosed K] in
theorem test_zero (z a b c : K) :
    zoom 1 1 (test z a b c 0 1) =
      x K^2*(probe z b c 0 1+MvPolynomial.C (-a)*y K) := by
  simp only [zoom,test,quad,probe,window,pairBase,map_pow,map_mul,map_sub,map_neg,
    subst_C,subst_x,subst_y,vertical_X,vertical_C,pow_zero,pow_one,one_mul]
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem test_zoom (z b c : K) (j k : ℕ) :
    zoom 1 1 (test z 0 b c j k) = x K^(2*k+j)*probe z b c j k := by
  have h := test_zero z 0 b c
  simp only [test,probe,neg_zero,map_zero,zero_mul,add_zero,pow_zero,pow_one,one_mul] at h
  rw [test,map_mul,map_pow,map_pow,h,show zoom 1 1 (y K) = x K*y K by simp [zoom],
    mul_pow,mul_pow,← pow_mul,pow_add,probe]
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem at_test (z b c : K) (j k : ℕ) (A : K[X]) :
    atCurve A (test z 0 b c j k) = shot z b c j k A := by
  simp [test,shot,square,quad]

end Fourth

end J2.Seven360
