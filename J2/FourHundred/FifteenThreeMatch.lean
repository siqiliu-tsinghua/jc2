module

public import J2.FourHundred.FifteenThreeBinomial
public import J2.Coefficients.Odd

/-! # The five free constants and uniqueness through order ten -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

def part (P : Plane K) (i : ℕ) :=
  x K^(2*i)*(y K^i*partialThird (5-i) P 6)

def model (P : Plane K) (a b c d e : K) :=
  part P 0+MvPolynomial.C a*part P 1+MvPolynomial.C b*part P 2+
    MvPolynomial.C c*part P 3+MvPolynomial.C d*part P 4+MvPolynomial.C e*part P 5

theorem action_pad (P R : Plane K) (n : ℕ) :
    action 5 P (x K^n*R) =
      x K^n*(action 5 P R + n*((yy P-3*P)*R)) := by
  have hx : xx (x K^n*R) = x K^n*(n*R+xx R) := by
    have he : x K*MvPolynomial.pderiv 0 (x K^n) = n*x K^n := by
      rw [scaled_diff_pow]; simp [x]
    rw [xx,MvPolynomial.pderiv_mul,xx]
    linear_combination R*he
  have hy : yy (x K^n*R) = x K^n*yy R := by
    simp [yy,x,mul_left_comm]
  simp only [action,drift,hx,hy]
  ring

theorem action_head (h : border P = 1) (hv : x K^n ∣ R) :
    coeffX (action 5 P R) n = -eulerOp (3*n) 6 (coeffX R n) := by
  obtain ⟨T,rfl⟩ := hv
  rw [action_pad,coeffX_of_pad,coeffX_of_pad]
  simp [action,drift,xx,yy,h,border_dy,eulerOp,map_ofNat]
  ring

theorem Mirror.part_ok [CharZero K] (h : Mirror P Q J) (hi : i ≤ 5) :
    x K^14 ∣ action 5 P (part P i) := by
  have he := action_shift P (partialThird (5-i) P 6) (5-i) i
  rw [Nat.sub_add_cancel hi] at he
  rw [part,he]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (h.approx _) _) _

theorem part_head (h : border P = 1) (i : ℕ) :
    coeffX (part P i) (2*i) = X^i := by
  rw [part,coeffX_of_pad,map_mul,map_pow,border_y,partial_border _ _ h,mul_one]

structure Match (P Q V : Plane K) (n : ℕ) : Prop where
  low : x K^n ∣ Q-V
  error : x K^14 ∣ action 5 P V

theorem Mirror.begin_match [CharZero K] (h : Mirror P Q J) : Match P Q (part P 0) 1 := by
  refine ⟨?_,h.part_ok (by decide)⟩
  rw [pow_one]
  apply x_dvd
  rw [map_sub,h.monic,← coeffX_zero,show 0 = 2*0 from rfl,part_head h.start,pow_zero,sub_self]

theorem Mirror.next [CharZero K] (h : Mirror P Q J) (k : Match P Q V n) (hn : n < 11) :
    eulerOp (3*n) 6 (coeffX (Q-V) n) = 0 := by
  have he := action_head h.start k.low
  rw [action_sub,coeffX_sub,h.high _ hn,coeffX_vanish k.error (by omega),sub_zero,
    eq_neg_iff_add_eq_zero,zero_add] at he
  exact he

theorem Mirror.odd [CharZero K] (h : Mirror P Q J) (k : Match P Q V n)
    (hn : n < 11) (ho : ¬ (6:ℤ) ∣ 3*n) : Match P Q V (n+1) :=
  ⟨dvd_succ_of_coeffX k.low (euler_zero (h.next k hn) ho),k.error⟩

theorem Mirror.even [CharZero K] (h : Mirror P Q J) (k : Match P Q V (2*i)) (hi : i ≤ 5) :
    ∃ a : K, Match P Q (V+MvPolynomial.C a*part P i) (2*i+1) := by
  have he := euler_single (n:=i) (h.next k (by omega)) (by decide) (by omega)
  refine ⟨(coeffX (Q-V) (2*i)).coeff i,?_,?_⟩
  · rw [← sub_sub]
    apply dvd_succ_of_coeffX (dvd_sub k.low (dvd_mul_of_dvd_right
      (show x K^(2*i) ∣ part P i from dvd_mul_right _ _) _))
    rw [coeffX_sub,coeffX_scale,part_head h.start,sub_eq_zero]
    exact he
  · rw [action_add,action_scale]
    exact dvd_add k.error (dvd_mul_of_dvd_right (h.part_ok hi) _)

theorem Mirror.matching [CharZero K] (h : Mirror P Q J) :
    ∃ a b c d e, Match P Q (model P a b c d e) 11 := by
  have h₀ := h.odd h.begin_match (by decide) (by decide)
  obtain ⟨a,h₁⟩ := h.even (i:=1) h₀ (by decide)
  obtain ⟨b,h₂⟩ := h.even (i:=2) (h.odd h₁ (by decide) (by decide)) (by decide)
  obtain ⟨c,h₃⟩ := h.even (i:=3) (h.odd h₂ (by decide) (by decide)) (by decide)
  obtain ⟨d,h₄⟩ := h.even (i:=4) (h.odd h₃ (by decide) (by decide)) (by decide)
  obtain ⟨e,h₅⟩ := h.even (i:=5) (h.odd h₄ (by decide) (by decide)) (by decide)
  exact ⟨a,b,c,d,e,h₅⟩

end J2.FourHundred.FifteenThree
