module

public import J2.SeventeenLink.Variance
public import J2.Quintic.Shift

/-! # A quadratic multiplier matching the exterior arc to second order -/

@[expose] public section
noncomputable section
namespace J2.SeventeenLink
open Polynomial Residue Poles

variable {K : Type*} [Field K]
    {P Q H L T R U V W A B : Plane K} {z a b c d e w u v r s p q t J : K}
    {f g S G F M N D : K[X]} {m n i j k l : ℕ}

def conic (a b : K) : Plane K :=
  y K^2-MvPolynomial.C a*(x K*y K)-MvPolynomial.C b*x K^2-y K

def symbol (a b : K) : K[X] := X^2-C a*X-C b

theorem conic_bound (a b : K) : Bound (dir 1 1) (conic a b) 2 :=
  ((((bound_y K _).pow 2).sub (((bound_x K _).mul (bound_y K _)).C_mul a)).sub
    (((bound_x K _).pow 2).C_mul b)).sub ((bound_y K _).mono (by decide))

theorem conic_deep (hf : f.eval 0 = 1) :
    Bound (inward 4 1) (translateY f (conic (f.coeff 1) (f.coeff 2))) (-3) := by
  let g := f^2-C (f.coeff 1)*(X*f)-C (f.coeff 2)*X^2-f
  have hg : X^3 ∣ g := by
    rw [← coeff_zero_eq_eval_zero] at hf
    apply X_pow_dvd_iff.mpr
    intro i hi
    interval_cases i <;>
      norm_num [g,sq,Seventeen.convolution,coeff_C,
        Finset.sum_range_succ,hf,coeff_X]
    ring
  obtain ⟨q,hq⟩ := hg
  have he : translateY f (conic (f.coeff 1) (f.coeff 2)) =
      x K^3*along q+y K*(y K+2*along f-MvPolynomial.C (f.coeff 1)*x K-1) := by
    rw [← along_X,← map_pow,← map_mul,← hq]
    simp only [g,conic,translateY,map_sub,map_mul,map_pow,along_C,along_X,subst_C,subst_x,subst_y]
    ring
  rw [he]
  exact (((bound_x K _).pow 3).mul (nonpos _ 4 1)).add
    (((bound_y K _).mul (nonpos _ 4 1)).mono (by decide))

theorem conic_zoom (a b : K) :
    zoom 1 1 (conic a b) = x K*(x K*vertical (symbol a b)-y K) := by
  simp only [zoom,conic,symbol,map_pow,map_sub,map_mul,subst_x,subst_y,subst_C,
    pow_one,vertical_C,vertical_X]
  ring

private theorem linear_row (P : Plane K) (a b : K) :
    let T := (12:Plane K)*(y K*P)+(x K*vertical (symbol a b)-y K)*radial 12 P
    x K^1 ∣ T ∧ coeffX T 1 = X*coeffX P 1+12*symbol a b*border P := by
  intro T
  have ht : T = (12:Plane K)*(vertical X*P)+
      (x K^1*(vertical (symbol a b)*radial 12 P)-vertical X*radial 12 P) := by
    simp [T,sub_mul,mul_assoc]
  have ht' (i : ℕ) : coeffX T i = 12*(X*coeffX P i)+
      (coeffX (x K^1*(vertical (symbol a b)*radial 12 P)) i-X*coeffX (radial 12 P) i) := by
    rw [ht,coeffX_add,coeffX_sub,coeffX_vertical_mul X (radial 12 P)]
    exact congrArg (· + _) ((coeffX_nat 12 _ i).trans (by rw [coeffX_vertical_mul]; rfl))
  constructor
  · apply dvd_succ_of_coeffX (i := 0) (by simp)
    rw [ht',coeffX_vanish (dvd_mul_right _ _) (by decide : 0 < 1),coeffX_radial]
    norm_num; ring
  · rw [ht',coeffX_of_pad,map_mul,border_vertical,← coeffX_zero (radial 12 P),
      coeffX_radial,coeffX_radial]
    norm_num; ring

theorem Gap.conic_degree (h : Gap 27 1 21 27 3 U V P Q)
    (hf : f.eval 0 = 1) (ht : Bound (inward 4 1) (translateY f U) (-48)) :
    (X*coeffX P 1+12*symbol (f.coeff 1) (f.coeff 2)*border P).natDegree ≤ 41 := by
  let a := f.coeff 1
  let b := f.coeff 2
  let W := (12:Plane K)*(y K*U)+conic a b*cut 54 U
  have hu : Bound (dir 1 1) U (↑(54:ℕ)) := h.left
  have hw : Bound (dir 1 1) W (↑(55:ℕ)) :=
    (nat_bound ((bound_y K _).mul hu) 12).add ((conic_bound a b).mul (cut_bound hu))
  have hw' : Bound (inward 4 1) (translateY f W) (-47) := by
    unfold W
    simp only [map_add,map_mul,map_ofNat]
    exact ((nat_bound ((nonpos _ 4 1).mul ht) 12).mono (by decide)).add
      ((conic_deep hf).mul (cut_deep ht 54))
  have h₀ : zoom 1 1 U = x K^42*P := h.first
  have h₁ : zoom 1 1 (cut 54 U) = x K^42*radial 12 P := cut_zoom h₀ 54
  have hz : zoom 1 1 W = x K^43*((12:Plane K)*(y K*P)+
      (x K*vertical (symbol a b)-y K)*radial 12 P) := by
    unfold W
    simp only [map_add,map_mul,map_ofNat,h₀,h₁,conic_zoom,
      show zoom 1 1 (y K) = x K*y K by simp [zoom]]
    ring
  obtain ⟨hT,hc⟩ := linear_row P a b
  rw [← hc]
  exact window hf hw (m := 47) hw' hz hT (k := 3) (by decide) rfl

end J2.SeventeenLink
