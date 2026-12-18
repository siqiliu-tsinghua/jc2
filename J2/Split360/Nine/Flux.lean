module

public import J2.Split360.Nine.Gap
public import J2.GD.Flux.Multiples

/-! # The positive primitive for the sixth root -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

open MvPolynomial GD

variable {K : Type*} [Field K] {P Q W S : Plane K} {f : Polynomial K} {J : K}
    {m d E r t k n F l j i : ℕ}

theorem flux36 (h : InverseJet E t r n P S f) (hf : f ≠ 0) (he : E = m+1)
    (hd : d*E = 36) (Q : Plane K) :
    let W := P*S^m
    x K^n ∣ (E:Plane K)*(vertical f*localJac (36+d) 60 (P*W) Q) +
      (↑(m*(t*E+r):ℕ):Plane K)*(vertical (Polynomial.derivative f)*(P*W*radial 60 Q)) -
      ((E:Plane K)+1)*(vertical f*(W*localJac 36 60 P Q)) := by
  dsimp only
  have hx := h.flux_pow hf Q 60 d m
  have he' : (↑(d*E:ℕ):ℤ)-↑(d*m:ℕ) = ↑d := by rw [he,mul_add,mul_one];omega
  rw [he',hd] at hx
  convert hx.mul_left P using 1
  simp only [localJac,radial,pderiv_mul,he]
  push_cast
  ring

theorem extract36 (h : InverseJet E t r n P S f) (hf : f ≠ 0) (he : E = m+1)
    (hd : d*E = 36) (hi : 95+(d+1) < n)
    (hj : localJac 36 60 P Q = MvPolynomial.C J*x K^95) :
    ∃ V : Polynomial K,
      (E:Polynomial K)*(f*Polynomial.derivative V) -
        (↑(m*(t*E+r):ℕ):Polynomial K)*(Polynomial.derivative f*V) =
      -((E:Polynomial K)+1)*Polynomial.C J*f*coeffX (P*S^m) (d+1) := by
  have hh := coeffX_eq (flux36 h hf he hd Q) hi
  refine ⟨coeffX (P*(P*S^m)*radial 60 Q) (95+(d+1)),?_⟩
  rw [hj,mul_left_comm (P*S^m),mul_comm (P*S^m) (x K^95),← vertical_C,← divergence,
    show (36+(d:ℤ))+60 = ↑(95+(d+1):ℕ) by omega,coeffX_add,coeffX_nat,
    coeffX_vertical_mul,coeffX_sub,coeffX_radial,Int.cast_natCast,sub_self,zero_mul,
    coeffX_dy,coeffX_nat,coeffX_vertical_mul,add_mul,one_mul,coeffX_add,coeffX_nat,
    coeffX_vertical_mul,coeffX_vertical_mul,coeffX_pad] at hh
  linear_combination -hh

theorem sixth_primitive [CharZero K] (hf : f ≠ 0) (hp : border P=f^90)
    (hj : localJac 36 60 P Q=MvPolynomial.C J*x K^95) :
    ∃ (k : ℕ) (W : Plane K) (V : Polynomial K), 90 ≤ k ∧ border W=f^k ∧
      x K^128 ∣ W^6-vertical f^(6*k-90)*P ∧
      6*(f*Polynomial.derivative V)-
        ((k:Polynomial K)*6-90)*(Polynomial.derivative f*V)=
        -7*Polynomial.C J*f*coeffX W 7 := by
  obtain ⟨t,S,_,h⟩ := inverseJet (show 0<6 by decide) hp 127
  obtain ⟨V,hV⟩ := extract36 h hf (m:=5) (d:=6) rfl rfl (by decide) hj
  refine ⟨90+t*5,P*S^5,V,by omega,?_,?_,?_⟩
  · rw [map_mul,map_pow,h.base,h.origin,pow_add,pow_mul]
  · rw [show 6*(90+t*5)-90=(t*6+90)*5 by omega,pow_mul]
    convert (pow_pad h.exact_mod 5).mul_right P using 1
    ring
  · push_cast at hV ⊢
    linear_combination hV

end J2.Split360.Nine
