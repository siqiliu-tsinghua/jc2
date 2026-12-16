module

public import J2.NineTwelve.Windows

/-! # The first nonvanishing coefficient of a weighted residue -/

@[expose] public section
noncomputable section
namespace J2.NineTwelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K]
    {P Q H R U V T W G A B : Plane K} {J u v w p q z a b l c d e t : K}
    {f g L M : K[X]} {m n i j k N : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

open DoubleRim

def small (b u w : K) :=
  (y K-MvPolynomial.C u)*(x K*y K-MvPolynomial.C b)-x K*MvPolynomial.C w*y K

def large (b u w : K) :=
  (x K^5*y K+MvPolynomial.C b)*(y K-x K^2*MvPolynomial.C w)-x K^7*MvPolynomial.C u*y K

theorem small_factor (b u w : K) :
    zoom 1 1 (center 0 (curve b u w)) = x K^1*small b u w := by
  simp [zoom,center,curve,small]
  ring

theorem large_factor (b u w : K) :
    zoom 5 7 (center b (curve b u w)) = x K^5*large b u w := by
  simp [zoom,center,curve,large]
  ring

theorem small_delay (b u w : K) : x K^1 ∣ zoom 1 3 (center u (small b u w)) := by
  refine ⟨y K*(x K^3*(x K*y K+MvPolynomial.C u)-MvPolynomial.C b)-
    x K^2*MvPolynomial.C w*(x K*y K+MvPolynomial.C u),?_⟩
  simp [zoom,center,small]
  ring

theorem large_delay (b u v w : K) :
    ∃ G, zoom 13 3 (bend v (center 0 (large b u w))) = x K^6*G ∧ border G = C (b*(v-w)) := by
  let L := x K^7*y K+MvPolynomial.C v
  refine ⟨(x K^21*L+MvPolynomial.C b)*(L-MvPolynomial.C w)-x K^21*MvPolynomial.C u*L,?_,?_⟩
  · simp [zoom,center,bend,shiftY,large,L]
    ring
  simp [L]

theorem weighted (hv : Value P (G*Q) m N i w) (hm : 0 < m)
    {a b l M : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hp : Bound (inward a b) P (-((a:ℤ)*m))) (hq : Bound (inward a b) Q (-((a:ℤ)*n)))
    (hg : zoom a b G = x K^l*H)
    (hj : j+(l+a*n) = b*i+a*(m-1)) (ht : a*m+((l+a*n)+M) ≤ b*N) :
    AtIndex (focus a b m P) (H*focus a b n Q) m M j w := by
  apply hv.zoom_to hm ha hb hp _ hj ht
  rw [map_mul,hg,expand_focus hq,pow_add]
  ring

variable [CharZero K]

/-- At the fivefold child a weight with nonzero constant term cannot
give zero at the leading index. -/
theorem compulsory (h : EndForm 2 3 5 3 (border P) (border Q) u (3*J)) (hj : J ≠ 0)
    (hg : border G = C c) (hv : AtIndex P (G*Q) 10 1 0 0) : c = 0 := by
  obtain ⟨T,hT,h₀,hd⟩ := hv.read_zero (by decide) (by decide) h.da
  rw [map_mul,hg] at hd
  by_contra hc
  have h' : border P ∣ border Q-C c⁻¹*T := by
    convert dvd_mul_of_dvd_right hd (C c⁻¹) using 1
    rw [mul_sub,← mul_assoc,← map_mul,inv_mul_cancel₀ hc,map_one,one_mul]
  have hL : (C c⁻¹*T).degree < 10 := by rwa [degree_C_mul (inv_ne_zero hc)]
  obtain ⟨hn,he⟩ := five_test (w := 0) h hj hL (by rw [coeff_C_mul,h₀,zero_mul,mul_zero]) h'
  simp [hn] at he

end J2.NineTwelve
