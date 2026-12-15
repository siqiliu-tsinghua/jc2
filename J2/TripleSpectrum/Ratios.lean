module

public import J2.TripleSpectrum.Mean
public import J2.TripleSpectrum.Spectrum

/-! # The two local quotients through orders two and three -/

@[expose] public section
noncomputable section
namespace J2.TripleSpectrum
open Polynomial Residue

variable {K : Type*} [Field K] {A B P Q R U V G W H : Plane K} {D L F T S : K[X]}
    {r s i j k a b n m : ℕ} {c d u v w z J : K}
    {f : ℕ → K}

/-- The two terms whose averages are measured by the residue tests. -/
def first (H : Plane K) (f : ℕ → K) :=
  H - x K*vertical (C (f 1)) + x K^2*vertical (C ((f 1)^2-f 2))

def second (H : Plane K) (f : ℕ → K) :=
  H^2 + (x K*vertical (C (f 1)))*H + x K^2*vertical (C (f 2)) + x K^3*vertical (C (f 3))

theorem Expansion.low (g : Expansion U V H F T f) :
    x K^4 ∣ V*H^4-series H f 4 := by
  have hd : x K^4 ∣ series H f 9-series H f 4 := by
    rw [series,series,show 9 = 4+5 by decide,Finset.sum_range_add,add_sub_cancel_left]
    apply Finset.dvd_sum
    intro j _
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (pow_dvd_pow _ (by omega : 4 ≤ 4+j)) _) _
  have he : x K^4 ∣ V*H^4-series H f 9 :=
    (dvd_sub_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide : 4 ≤ 9)) _)).mp
      ((pow_dvd_pow _ (by decide : 4 ≤ 10)).trans g.relation)
  simpa only [sub_add_sub_cancel] using dvd_add he hd

theorem Expansion.initial (g : Expansion U V H F T f) (hv : border V = 1) : f 0 = 1 := by
  have hh := coeffX_eq g.low (by decide : 0 < 4)
  norm_num [series,wave,Finset.sum_range_succ,hv,g.unit] at hh
  simpa using congrArg (Polynomial.eval 0) hh.symm

theorem Expansion.right (g : Expansion U V H F T f) (hv : border V = 1) :
    x K^4 ∣ V-U*second H f := by
  have he : x K^4 ∣ (V-U*second H f)*H^4 := by
    have hh : x K ∣ H^2-H^3 := x_dvd (by simp [g.unit])
    have hc := (pow_dvd_pow _ (by decide : 4 ≤ 10)).trans g.cube
    obtain ⟨R,hR⟩ := hc
    obtain ⟨S,hS⟩ := hh
    obtain ⟨Z,hZ⟩ := g.low
    refine ⟨Z-R*second H f*H^4+S*H^4*MvPolynomial.C (f 3),?_⟩
    simp only [series,Finset.sum_range_succ,Finset.sum_range_zero,wave,g.initial hv,map_one,
      Nat.reduceSub] at hZ
    unfold second
    simp only [vertical_C]
    linear_combination hZ -
      (H^2+x K*MvPolynomial.C (f 1)*H+x K^2*MvPolynomial.C (f 2)+x K^3*MvPolynomial.C (f 3))*H^4*hR +
      x K^3*H^4*MvPolynomial.C (f 3)*hS
  exact x_pow_cancel_left (by simp [g.unit]) he

theorem Expansion.product (g : Expansion U V H F T f) :
    x K^3 ∣ U-first H f*second H f := by
  obtain ⟨R,hR⟩ := (pow_dvd_pow _ (by decide : 3 ≤ 10)).trans g.cube
  obtain ⟨S,hS⟩ := x_dvd (show border (H^2-H) = 0 by simp [g.unit])
  let a : Plane K := MvPolynomial.C (f 1)
  let b : Plane K := MvPolynomial.C (f 2)
  let c : Plane K := MvPolynomial.C (f 3)
  refine ⟨R-(a^2-b)*S-c*H+a*b-(a^2-b)*a*H+
    x K*(a*c-(a^2-b)*b)-x K^2*(a^2-b)*c,?_⟩
  simp only [first,second,vertical_C,map_sub,map_pow]
  change U-(H-x K*a+x K^2*(a^2-b))*(H^2+x K*a*H+x K^2*b+x K^3*c) = _
  linear_combination hR-x K^2*(a^2-b)*hS

theorem Expansion.left (g : Expansion U V H F T f) (hv : border V = 1) :
    x K^3 ∣ U^2-V*first H f := by
  obtain ⟨R,hR⟩ := g.product
  obtain ⟨S,hS⟩ := (pow_dvd_pow _ (by decide : 3 ≤ 4)).trans (g.right hv)
  refine ⟨R*U-S*first H f,?_⟩
  linear_combination U*hR-first H f*hS

theorem first_row (H : Plane K) (f : ℕ → K) :
    coeffX (first H f) 2 = coeffX H 2 + C ((f 1)^2-f 2) := by
  rw [first,coeffX_add,coeffX_sub,coeffX_x_vertical,← pow_one (x K),coeffX_x_vertical]
  simp

theorem second_row (hu : border H = 1) (f : ℕ → K) :
    coeffX (second H f) 3 =
      2*(coeffX H 3+coeffX H 1*coeffX H 2)+C (f 1)*coeffX H 2+C (f 3) := by
  rw [second,coeffX_add,coeffX_add,coeffX_add,coeffX_x_vertical,coeffX_x_vertical,
      pow_two,coeffX_mul,coeffX_mul,← pow_one (x K)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,coeffX_x_vertical,Nat.reduceSub,
    coeffX_zero,hu]
  norm_num
  ring

end J2.TripleSpectrum
