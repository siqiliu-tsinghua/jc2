module

public import J2.GD.Flux.Multiples

/-! # A primitive attached to a positive power of a local root -/

@[expose] public section
noncomputable section
namespace J2.Split360
open Polynomial
open scoped Classical

open MvPolynomial GD

variable {K : Type*} [Field K] {P Q W S : Plane K} {f : Polynomial K} {J : K}
    {m d E r t k n F l j i : ℕ}

structure Jet (E k r n : ℕ) (P W : Plane K) (f : Polynomial K) : Prop where
  base : border W = f^k
  first : border P = f^r
  flow : x K^n ∣ (E:Plane K)*(P*radial 0 W)-W*radial 0 P

theorem jet (h : InverseJet E t r n P S f) (hf : f ≠ 0) (he : E = m+1) :
    Jet E (r+t*m) r n P (P*S^m) f := by
  refine ⟨by rw [map_mul,map_pow,h.base,h.origin,pow_add,pow_mul],h.origin,?_⟩
  apply x_pow_cancel (show border S ≠ 0 by rw [h.base];exact pow_ne_zero _ hf)
  convert (h.along_x hf).mul_left (-(m:Plane K)*P*S^m) using 1
  rw [he,radial,radial,pderiv_mul]
  push_cast
  linear_combination -((m:Plane K)+1)*x K*P^2*scaled_diff_pow S 0 m

theorem flux (h : InverseJet E t r n P S f) (hf : f ≠ 0) (he : E = m+1)
    (hd : d*E = 45) (Q : Plane K) :
    let W := P*S^m
    x K^n ∣ (E:Plane K)*(vertical f*localJac (45+d) 60 (P*W) Q) +
      (↑(m*(t*E+r):ℕ):Plane K)*(vertical (Polynomial.derivative f)*(P*W*radial 60 Q)) -
      ((E:Plane K)+1)*(vertical f*(W*localJac 45 60 P Q)) := by
  dsimp only
  have hx := h.flux_pow hf Q 60 d m
  have he' : (↑(d*E:ℕ):ℤ)-↑(d*m:ℕ) = ↑d := by rw [he,mul_add,mul_one];omega
  rw [he',hd] at hx
  convert hx.mul_left P using 1
  simp only [localJac,radial,pderiv_mul,he]
  push_cast
  ring

theorem extract (h : InverseJet E t r n P S f) (hf : f ≠ 0) (he : E = m+1)
    (hd : d*E = 45) (hi : 104+(d+1) < n)
    (hj : localJac 45 60 P Q = MvPolynomial.C J*x K^104) :
    ∃ V : Polynomial K,
      (E:Polynomial K)*(f*Polynomial.derivative V) -
        (↑(m*(t*E+r):ℕ):Polynomial K)*(Polynomial.derivative f*V) =
      -((E:Polynomial K)+1)*Polynomial.C J*f*coeffX (P*S^m) (d+1) := by
  have hh := coeffX_eq (flux h hf he hd Q) hi
  refine ⟨coeffX (P*(P*S^m)*radial 60 Q) (104+(d+1)),?_⟩
  rw [hj,mul_left_comm (P*S^m),mul_comm (P*S^m) (x K^104),← vertical_C,← divergence,
    show (45+(d:ℤ))+60 = ↑(104+(d+1):ℕ) by omega,coeffX_add,coeffX_nat,
    coeffX_vertical_mul,coeffX_sub,coeffX_radial,Int.cast_natCast,sub_self,zero_mul,
    coeffX_dy,coeffX_nat,coeffX_vertical_mul,add_mul,one_mul,coeffX_add,coeffX_nat,
    coeffX_vertical_mul,coeffX_vertical_mul,coeffX_pad] at hh
  linear_combination -hh

theorem positive [CharZero K] (hf : f ≠ 0) (hp : border P = f^15)
    (hj : localJac 45 60 P Q = MvPolynomial.C J*x K^104)
    (he : E = m+1) (hd : d*E = 45) (hi : 104+(d+1) < 128) (hm : 3 ≤ m) :
    ∃ k W V, 60 ≤ k ∧ Jet E k 15 128 P W f ∧
      (E:Polynomial K)*(f*Polynomial.derivative V) -
        ((k:Polynomial K)*(E:Polynomial K)-15)*(Polynomial.derivative f*V) =
      -((E:Polynomial K)+1)*Polynomial.C J*f*coeffX W (d+1) := by
  obtain ⟨t,S,ht,h⟩ := inverseJet (show 0 < E by omega) hp 127
  obtain ⟨V,hV⟩ := extract h hf he hd hi hj
  refine ⟨15+t*m,P*S^m,V,by have := Nat.mul_le_mul ht hm;omega,jet h hf he,?_⟩
  rw [← hV]
  push_cast
  rw [he]
  push_cast
  ring

end J2.Split360
