module

public import J2.AxisEight.Input

/-! # The seven transport equations with one common denominator -/

@[expose] public section
noncomputable section
namespace J2.AxisEight
open Polynomial Residue IntegralAxis

variable {K : Type*} [Field K] {P Q U V W Z T : Plane K} {J j k z a u v w c e : K}
    {A B F G H I M N D E R L p q f g h b d r s t : K[X]} {i l m n : ℕ}

/-- The derivative acting on numerators after multiplication by d^13. -/
def diff (d r : K[X]) := d*derivative r-13*derivative d*r

def transport (P : Plane K) (d : K[X]) (T : Plane K) :=
  vertical d*jac P T-13*MvPolynomial.pderiv 0 P*vertical (derivative d)*T

theorem transport_add (P : Plane K) (d : K[X]) (U V : Plane K) :
    transport P d (U+V) = transport P d U+transport P d V := by
  simp only [transport,jac_add_right]
  ring

theorem transport_sub (P : Plane K) (d : K[X]) (U V : Plane K) :
    transport P d (U-V) = transport P d U-transport P d V := by
  simp only [transport,jac_sub_right]
  ring

theorem vertical_jac (P : Plane K) (r : K[X]) :
    jac P (vertical r) = MvPolynomial.pderiv 0 P*vertical (derivative r) := by
  rw [jac,vertical_dx,vertical_dy,mul_zero,sub_zero]

theorem transport_base (P Q : Plane K) (d : K[X]) :
    transport P d (vertical (d^13)*Q) = vertical (d^14)*jac P Q := by
  rw [transport,map_pow,jac_mul_right,jac_pow_right,vertical_jac,map_pow]
  norm_num
  ring

def delta (P : Plane K) := P-vertical (border P)

theorem delta_jac (hd : derivative (border P) = d) :
    jac P (delta P) = -(MvPolynomial.pderiv 0 P*vertical d) := by
  rw [delta,jac_sub_right,jac_self,vertical_jac,hd,zero_sub]

def series (P : Plane K) (r : ℕ → K[X]) : ℕ → Plane K
  | 0 => vertical (r 0)
  | n+1 => series P r n + delta P^(n+1)*vertical (r (n+1))

theorem transport_term (hd : derivative (border P) = d) (r : K[X]) (n : ℕ) :
    transport P d (delta P^(n+1)*vertical r) =
      MvPolynomial.pderiv 0 P*delta P^(n+1)*vertical (diff d r)-
      MvPolynomial.pderiv 0 P*delta P^n*vertical ((n+1:K[X])*d^2*r) := by
  rw [transport,jac_mul_right,jac_pow_right,delta_jac hd,vertical_jac,Nat.add_sub_cancel]
  simp only [diff,map_sub,map_mul,map_pow,map_ofNat,map_add,map_one,map_natCast,Nat.cast_add,
    Nat.cast_one]
  ring

theorem series_identity {ρ : ℕ → K[X]} (hd : derivative (border P) = d)
    (he : ∀ i < n, diff d (ρ i) = (i+1:K[X])*d^2*ρ (i+1)) :
    transport P d (series P ρ n) =
      MvPolynomial.pderiv 0 P*delta P^n*vertical (diff d (ρ n)) := by
  induction n with
  | zero =>
    simp only [series,transport,pow_zero,vertical_jac,diff,map_sub,map_mul,map_ofNat]
    ring
  | succ n ih =>
    rw [series,transport_add,ih (fun i hi => he _ (by omega)),he n (by omega),transport_term hd]
    ring

theorem series_border {ρ : ℕ → K[X]} (P : Plane K) (n : ℕ) :
    border (series P ρ n) = ρ 0 := by
  induction n with
  | zero => simp [series]
  | succ n ih => simp [series,delta,ih]

theorem transport_pad (P U : Plane K) (d : K[X]) (n : ℕ) :
    transport P d (x K^(n+1)*U) =
    x K^n*(x K*transport P d U-(n+1:Plane K)*vertical d*MvPolynomial.pderiv 1 P*U) := by
  have hj : jac P (x K) = -MvPolynomial.pderiv 1 P := by rw [jac_swap,jac_x]
  rw [transport,jac_mul_right,jac_pow_right,hj,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,
    transport,pow_succ]
  ring

variable [CharZero K]

theorem transport_dvd (hd : derivative (border P) = d) (hn : d ≠ 0) (hb : border T = 0)
    (he : x K^n ∣ transport P d T) : x K^(n+1) ∣ T := by
  induction n with
  | zero => rw [zero_add,pow_one];exact x_dvd hb
  | succ n ih =>
    obtain ⟨U,hU⟩ := ih ((pow_dvd_pow _ (by omega : n ≤ n+1)).trans he)
    obtain ⟨V,hV⟩ := he
    rw [hU,transport_pad,pow_succ (x K) n,mul_assoc (x K^n)] at hV
    have ht := congrArg border (mul_left_cancel₀
      (pow_ne_zero _ (show x K ≠ 0 from MvPolynomial.X_ne_zero 0)) hV)
    have hc : (n+1:K[X]) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simp only [map_sub,map_mul,border_x,border_vertical,border_dy,hd,zero_mul,zero_sub,
      map_add,map_natCast,map_one,neg_eq_zero,mul_eq_zero,hc,hn,false_or] at ht
    rw [hU,pow_succ]
    exact mul_dvd_mul_left _ (x_dvd ht)

theorem seventh {ρ : ℕ → K[X]} (hd : derivative (border P) = d) (hn : d ≠ 0)
    (h₀ : ρ 0 = d^13*border Q)
    (he : ∀ i < 7, diff d (ρ i) = (i+1:K[X])*d^2*ρ (i+1))
    (hq : Bound (axis 0) Q 4) (hj : jac P Q = MvPolynomial.C J*x K^6) :
    coeffX (series P ρ 7) 5 = 0 ∧ coeffX (series P ρ 7) 6 = 0 ∧
      7*d^2*coeffX (series P ρ 7) 7 = d^14*C J := by
  let T := vertical (d^13)*Q-series P ρ 7
  have hb : border T = 0 := by
    rw [show T = _ from rfl,map_sub,map_mul,border_vertical,series_border,h₀,sub_self]
  obtain ⟨W,hW⟩ := x_dvd (P := delta P) (by rw [delta,map_sub,border_vertical,sub_self])
  have ht : ∃ V, transport P d T =
      x K^6*(vertical (d^14)*MvPolynomial.C J+x K*V) := by
    refine ⟨-(MvPolynomial.pderiv 0 P*W^7*vertical (diff d (ρ 7))),?_⟩
    rw [show T = _ from rfl,transport_sub,transport_base,series_identity hd he,hj,hW]
    ring
  obtain ⟨V,hV⟩ := ht
  have hh := transport_dvd hd hn hb (show x K^6 ∣ transport P d T from ⟨_,hV⟩)
  have low (i : ℕ) (hi : 4 < i) (hi' : i < 7) : coeffX (series P ρ 7) i = 0 := by
    have hv := coeffX_vanish hh hi'
    unfold T at hv
    rw [coeffX_sub,coeffX_vertical_mul,hq.coeffX_zero (by omega),mul_zero,zero_sub,neg_eq_zero] at hv
    exact hv
  refine ⟨low 5 (by decide) (by decide),low 6 (by decide) (by decide),?_⟩
  obtain ⟨U,hU⟩ := hh
  rw [hU,transport_pad] at hV
  have hx := congrArg border (mul_left_cancel₀
    (pow_ne_zero _ (show x K ≠ 0 from MvPolynomial.X_ne_zero 0)) hV)
  have hy := congrArg (fun S => coeffX S 7) hU
  unfold T at hy
  rw [coeffX_sub,coeffX_vertical_mul,hq.coeffX_zero (by decide),mul_zero,
    coeffX_pad (m := 7) (n := 0),coeffX_zero] at hy
  simp only [map_sub,map_add,map_mul,border_x,border_vertical,border_dy,hd,border_C,
    zero_mul,zero_sub,map_natCast,map_one,add_zero,← hy] at hx
  norm_num at hx
  linear_combination hx

end J2.AxisEight
