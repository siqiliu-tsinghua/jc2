module

public import J2.EightOrbits.Select
public import J2.Residue.Multiplier

/-! # A quartic weight after a translation starting at the second order -/

@[expose] public section
noncomputable section
namespace J2.EightOrbits
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H G R S T : Plane K} {f L A B : K[X]} {z w a b c J v : K} {i j k n m l N : ℕ}

omit [CharZero K] [IsAlgClosed K]

theorem digits (p : K[X]) : ∃ a b : K, ∃ B, p = C a + X*(C b+X*B) := by
  obtain ⟨A,hA⟩ := X_dvd_iff.mpr (show (p-C (p.eval 0)).coeff 0 = 0 by
    rw [coeff_zero_eq_eval_zero]; simp)
  obtain ⟨B,hB⟩ := X_dvd_iff.mpr (show (A-C (A.eval 0)).coeff 0 = 0 by
    rw [coeff_zero_eq_eval_zero]; simp)
  exact ⟨p.eval 0,A.eval 0,B,by rw [← hB,add_sub_cancel,← hA,add_sub_cancel]⟩

def line (A : K[X]) := y K - along A

def cut (z c : K) (W : Plane K) := W - MvPolynomial.C z - MvPolynomial.C c*x K

def quartic (z c a b : K) (W : Plane K) :=
  (W*cut z c W - MvPolynomial.C (a*z)*x K^2)*cut z c W^2 +
    MvPolynomial.C ((a*c+b*z)*z)*(x K^3*cut z c W)

def test (A : K[X]) (z c a b : K) (j : ℕ) :=
  quartic z c a b (line A)^j

theorem level (A : K[X]) (z c a b : K) (j : ℕ) :
    Level (dir 1 1) (translateY A (test A z c a b j)) (4*j) := by
  have hy : Bound (dir 1 1) (y K) 1 := bound_y _ _
  have hx : Bound (dir 1 1) (x K) 1 := bound_x _ _
  have ht : Bound (dir 1 1) (cut z c (y K)) 1 :=
    (hy.sub ((bound_C _ z).mono (by decide))).sub (hx.C_mul c)
  have hg : Bound (dir 1 1) (quartic z c a b (y K)) 4 :=
    (((hy.mul ht).sub ((hx.pow 2).C_mul (a*z))).mul (ht.pow 2)).add
      (((hx.pow 3).mul ht).C_mul _)
  have he : translateY A (test A z c a b j) = quartic z c a b (y K)^j := by
    simp [translateY,test,line,quartic,cut,subst_along]
  rw [he]
  exact (hg.pow j).mono (by simp; omega)

private theorem cancel {X W T : Plane K} (z c a b : Plane K)
    (hw : W = -a*X^22-b*X^33+X^38*T) :
    let F := W-z-c*X^11
    X^38 ∣ (W*F-a*z*(X^11)^2)*F^2+(a*c+b*z)*z*((X^11)^3*F) := by
  intro F
  have hf : F = W-z-c*X^11 := rfl
  obtain ⟨U,hU⟩ : X^22 ∣ W := ⟨-a-b*X^11+X^16*T,by rw [hw]; ring⟩
  have he : W*F-a*z*(X^11)^2 = (a*c+b*z)*X^33+X^38*(X^6*U^2+b*c*X^6-T*(z+c*X^11)) := by
    rw [hf,mul_sub,mul_sub,show W*W = X^44*U^2 by rw [hU]; ring,hw]
    ring
  obtain ⟨V,hV⟩ : X^5 ∣ F+z := ⟨X^17*U-c*X^6,by rw [hf,hU]; ring⟩
  refine ⟨(X^6*U^2+b*c*X^6-T*(z+c*X^11))*F^2+(a*c+b*z)*V*F,?_⟩
  rw [he]
  linear_combination (a*c+b*z)*X^33*F*hV

theorem zero_weight (hA : A = X^2*(C a+X*(C b+X*B))) (z c : K) (j : ℕ) :
    x K^(38*j) ∣ zoom 38 11 (test A z c a b j) := by
  let W := zoom 38 11 (line A)
  have hw : W = -MvPolynomial.C a*x K^22-MvPolynomial.C b*x K^33+
      x K^38*(y K-x K^6*zoom 38 11 (along B)) := by
    simp [W,line,hA,zoom]; ring
  have h₂ : x K^38 ∣ zoom 38 11 (quartic z c a b (line A)) := by
    simpa only [quartic,cut,map_add,map_sub,map_mul,map_pow,zoom,subst_x,subst_C,W] using
      cancel (MvPolynomial.C z) (MvPolynomial.C c) _ _ hw
  rw [test,map_pow,pow_mul]
  exact pow_dvd_pow_of_dvd h₂ j

/-- On passing to the threefold parameter the leading test becomes
a power of the cube of the new position. -/
theorem target (hA : X^2 ∣ A) (z c a b : K) (T : Plane K) :
    ∃ W : Plane K,
      Residue.test 4 3 z c T (quartic z c a b (line A)) = x K^12*W ∧
      border W = C z*X^3 := by
  let τ := Residue.test 4 3 z c T
  let R := τ (line A)
  obtain ⟨D,hD⟩ := hA
  let Y := y K+x K^2*(T-τ (along D))
  have hy : border Y = X := by simp [Y]
  have hr : R = MvPolynomial.C z+MvPolynomial.C c*x K^3+x K^4*Y := by
    simp [R,Y,τ,Residue.test,line,hD]; ring
  have hx : τ (x K) = x K^3 := subst_x ..
  have hC (u : K) : τ (MvPolynomial.C u) = MvPolynomial.C u := subst_C ..
  have he : τ (cut z c (line A)) = x K^4*Y := by
    change τ (line A - _ - _) = _
    rw [map_sub,map_sub,map_mul,hx,hC,hC]
    change R - MvPolynomial.C z - MvPolynomial.C c*x K^3 = _
    rw [hr]; ring
  let G := R*Y^3-MvPolynomial.C (a*z)*(x K^2*Y^2)+MvPolynomial.C ((a*c+b*z)*z)*(x K*Y)
  have hg : τ (quartic z c a b (line A)) = x K^12*G := by
    simp only [quartic,G,R,map_add,map_sub,map_mul,map_pow,he,hx,hC]
    ring
  refine ⟨G,hg,?_⟩
  simp [G,hr,hy]

end J2.EightOrbits
