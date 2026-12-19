module

public import J2.Octuple380.Read

/-! # The three leading coefficients transferred from the central face -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Residue Poles
open scoped Classical

open IntegralAxis TwoRoots IntegralThree MvPolynomial
variable {K : Type*} [Field K] {P Q H U V F G T W S : Plane K}
    {f g A B R : Polynomial K} {z a b c d u v w J e : K} {i j m n k l : ℕ}

open Cover

structure High (F : Plane K) : Prop where
  weight : Bound (dir 2 1) F 9
  top : entry F 0 9 ≠ 0
  middle : entry F 1 7 ≠ 0
  square : 3*entry F 0 9*entry F 2 5 = entry F 1 7^2

theorem head [CharZero K] {p q r : K} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (ha : Bound (dir 1 1) P 57) (hg : Grid P 1 2 57)
    (hf : Focus P (Polynomial.C p*(Polynomial.C q*Polynomial.X^3+Polynomial.C r*Polynomial.X)^3))
    (he : Bound side (openChart d u e 57 P) 3) :
    ∃ a b : K, High (layer a b 3 (openChart d u e 57 P)) := by
  obtain ⟨a,b,V,Z,W,S,hv,hz,hs,h₁,h₂,h₃⟩ := positioned hf d u e
  let F := layer a b 3 (openChart d u e 57 P)
  have hv' : OnAxis (embed K V) (Polynomial.C 1) := hv ▸ OnAxis.poly V
  have hz' : OnAxis (embed K Z) (Polynomial.C 1*Polynomial.X) := hz ▸ OnAxis.poly Z
  have hc : OnAxis (embed K (x K)^(9:ℤ)*readRat (dir 2 1) F (embed K V) (embed K Z))
      (Polynomial.C p*(Polynomial.C q*Polynomial.X^3+Polynomial.C r*Polynomial.X)^3) := by
    unfold F
    rw [read ha hg he hv h₁ h₂ h₃]
    have hh := OnAxis.poly (V^3*S)
    rw [map_mul border,map_pow border,hv,hs,map_one,one_pow,one_mul] at hh
    exact hh
  have hw := OnAxis.bound (by decide) one_ne_zero one_ne_zero hv' hz' hc
  have eq (i j : ℕ) (hi : 2*i+j = 9) :
      entry F i j = (Polynomial.C p*(Polynomial.C q*Polynomial.X^3+Polynomial.C r*Polynomial.X)^3).coeff j := by
    simpa using (OnAxis.leading hw (by decide) hv' hz' hc (i := i) (j := j)
      (by rw [wt_dir,idx_left,idx_right]; omega)).symm
  have heq : Polynomial.C p*(Polynomial.C q*Polynomial.X^3+Polynomial.C r*Polynomial.X)^3 =
      Polynomial.C (p*q^3)*Polynomial.X^9+Polynomial.C (3*p*q^2*r)*Polynomial.X^7+
      Polynomial.C (3*p*q*r^2)*Polynomial.X^5+Polynomial.C (p*r^3)*Polynomial.X^3 := by
    simp only [map_mul,map_pow,map_ofNat]
    ring
  refine ⟨a,b,hw,?_,?_,?_⟩
  · rw [eq 0 9 rfl,heq]
    simp only [Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow]
    norm_num [hp,hq]
  · rw [eq 1 7 rfl,heq]
    simp only [Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow]
    norm_num [hp,hq,hr]
  rw [eq 0 9 rfl,eq 1 7 rfl,eq 2 5 rfl,heq]
  simp only [Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow]
  norm_num
  ring

end J2.Octuple380
