module

public import J2.ThreeEightyFour.FourOdd

/-! # The variation of the bracket at an odd index -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.FourOrbit
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H U V R : Plane K} {z w a b c d J : K} {f : K[X]} {i j n p : ℕ}
    {A B U₁ V₁ : K[X]} {k m u v w₁ r : K}

def pulse (k m : K) := C k*X^3+C m*X
def rate (w u : K) := C w*X^2+C u

def Flow (k m w u l : K) (A U : K[X]) : Prop :=
  X^3*U = pulse k m*derivative A + C l*rate w u*A

def forcing (a c : K) (n : ℕ) :=
  if n = 9 then 3*c/a else if n = 11 then 3/a else 0

theorem form_row (a b c : K) (i : ℕ) :
    coeffX (baseForm a b c) i =
      (if i = 0 then C a*X^3 else 0) + (if i = 6 then C b*X else 0) +
        (if i = 9 then C c else 0) + (if i = 11 then 1 else 0) := by
  have he : baseForm a b c =
      x K^0*vertical (C a*X^3) + x K^6*vertical (C b*X) +
        x K^9*vertical (C c) + x K^11*vertical 1 := by
    simp [baseForm]; ring
  simp only [he,coeffX_add,coeffX_x_vertical]

theorem read_form (ha : a ≠ 0) (hn : n%2 = 1) (hs : n ≤ 11) (hc : 9 < n → c = 0)
    (hj : localJac 12 16 P Q = MvPolynomial.C d*baseForm a b c^3) :
    coeffX (localJac 12 16 P Q) n = C (d*a^3)*C (forcing a c n)*X^6 := by
  have ht : OddGap (baseForm a b c) n := by
    intro i hi he
    rw [form_row]
    split_ifs <;> first | omega | simp [hc (by omega)] | simp
  have hb : border (baseForm a b c) = C a*X^3 := by simp [baseForm]
  rw [hj,coeffX_scale,ht.power hn,hb,form_row]
  have hh (z : K) : C a*C (3*z/a) = 3*C z := by
    rw [← map_mul,mul_div_cancel₀ _ ha,map_mul,map_ofNat]
  have hv : C a*C (3/a) = 3 := by rw [← map_mul,mul_div_cancel₀ _ ha,map_ofNat]
  unfold forcing
  split_ifs <;> try omega
  all_goals
    simp only [Nat.cast_ofNat,show (3:ℕ)-1 = 2 by decide,map_zero,map_mul,map_pow]
    first | linear_combination -C d*C a^2*X^6*hv |
      linear_combination -C d*C a^2*X^6*hh c | ring

theorem base_row (hj : localJac 12 16 P Q = MvPolynomial.C d*baseForm a b c^3) :
    12*border P*derivative (border Q)-16*border Q*derivative (border P) = C (d*a^3)*X^9 := by
  have he := congrArg border hj
  rw [border_localJac] at he
  norm_num [baseForm,map_ofNat] at he ⊢
  linear_combination he

theorem read_variation (h : OddGap P n) (g : OddGap Q n) (hn : n%2 = 1) :
    coeffX (localJac 12 16 P Q) n =
      derivative (swing (border P) (border Q) (coeffX P n) (coeffX Q n)) +
      (28-n:K[X])*(derivative (border Q)*coeffX P n - derivative (border P)*coeffX Q n) := by
  rw [h.jac g hn]
  norm_num [swing,derivative_mul]
  ring

theorem separate {A B U V : K[X]} (hJ : J ≠ 0)
    (he : 12*A*derivative B-16*B*derivative A = C J*X^9)
    (ht : swing A B U V = C J*X^6*pulse k m)
    (hw : derivative B*U - derivative A*V = C J*X^6*rate w u) :
    Flow k m w u 12 A U ∧ Flow k m w u 16 B V := by
  have hn := mul_ne_zero (C_ne_zero.mpr hJ) (pow_ne_zero 6 (X_ne_zero (R := K)))
  unfold swing at ht
  constructor
  · apply mul_left_cancel₀ hn
    norm_num only [map_ofNat]
    linear_combination -U*he + derivative A*ht + 12*A*hw
  apply mul_left_cancel₀ hn
  norm_num only [map_ofNat]
  linear_combination -V*he + derivative B*ht + 16*B*hw

theorem rate_eq {S : K[X]} (hn : (28:K)-n ≠ 0)
    (hw : (28-n:K)*w = -9*k) (hu : (28-n:K)*u = r-7*m)
    (he : derivative (C J*X^6*(C k*X^3+C m*X)) + (28-n:K[X])*S = C J*C r*X^6) :
    S = C J*X^6*rate w u := by
  have h₁ := congrArg (C : K →+* K[X]) hw
  have h₂ := congrArg (C : K →+* K[X]) hu
  apply mul_left_cancel₀ (C_ne_zero.mpr hn)
  norm_num [map_ofNat,rate,derivative_mul,derivative_pow] at h₁ h₂ he
  simp only [map_sub,map_ofNat,map_natCast,rate]
  linear_combination he - C J*X^8*h₁-C J*X^6*h₂

structure Response (A B U V : K[X]) (n : ℕ) (r k m w u : K) : Prop where
  first : Flow k m w u 12 A U
  second : Flow k m w u 16 B V
  high : (28-n:K)*w = -9*k
  low : (28-n:K)*u = r-7*m
  early : n < 7 → m = 0

theorem response [CharZero K] [IsAlgClosed K] (hp : Table P 3) (hq : Table Q 4)
    (hd : d ≠ 0) (ha : a ≠ 0)
    (hj : localJac 12 16 P Q = MvPolynomial.C d*baseForm a b c^3)
    (h : OddGap P n) (g : OddGap Q n) (hn : n%2 = 1) (hs : n ≤ 11) (hc : 9 < n → c = 0) :
    ∃ k m w u : K, Response (border P) (border Q) (coeffX P n) (coeffX Q n)
      n (forcing a c n) k m w u := by
  have hJ := mul_ne_zero hd (pow_ne_zero 3 ha)
  obtain ⟨k,m,hm,ht⟩ := swing_pair hp hq hd hj h g hn hs hJ
  have hl : (28:K)-n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : 28 ≠ n))
  let w := (-9*k)/(28-n:K)
  let u := (forcing a c n-7*m)/(28-n:K)
  have hw : (28-n:K)*w = -9*k := mul_div_cancel₀ _ hl
  have hu : (28-n:K)*u = forcing a c n-7*m := mul_div_cancel₀ _ hl
  have he := (read_variation h g hn).symm.trans (read_form ha hn hs hc hj)
  rw [ht] at he
  have ht' := separate hJ (base_row hj) ht (rate_eq hl hw hu he)
  exact ⟨k,m,w,u,ht'.1,ht'.2,hw,hu,hm⟩

end J2.ThreeEightyFour.FourOrbit
