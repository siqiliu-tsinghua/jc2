module

public import J2.IntegralTwo.Second

/-! # The four top source rows at two conjugate quintuple points -/

@[expose] public section
noncomputable section
namespace J2.TwinQuint
open Polynomial Residue IntegralAxis IntegralTwo

variable {K : Type*} [Field K] [CharZero K] {P Q H₀ : Plane K}
    {A B F G H I N U V T W R S L M : K[X]} {a b c d e u s v w j h z J : K} {i n m : ℕ}

theorem five [IsAlgClosed K] (h : Branch P Q H₀ z 66 2 5 55 11 11 2 11 9 5) :
    ∃ (U V : Plane K) (R : Polynomial K) (J : K), QuadraticPair 2 5 U V R J := by
  obtain ⟨U,V,L,g⟩ := unit h (γ := 13) rfl rfl (by decide) (by decide) (by decide)
  obtain ⟨ha,hb⟩ := Cover.positive_zero h
  have h₀ : (GD.unitLeading (col H₀)).rootMultiplicity 0 = 1 := by omega
  obtain ⟨a,hz,hr,_⟩ := Cover.orbit h
  obtain ⟨_,_,path,_,tie⟩ := (g.toFace.chart (hr a rfl) (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 2 1) rfl
  obtain ⟨t,rfl,rfl⟩ := Sixfold.linear path tie (by decide)
  obtain ⟨F,G,L',hM⟩ := IntegralTwo.model g hz (quadratic hz t)
    (by simpa [near,OneForty.near,shiftY] using tie) h₀ rfl (by decide) rfl
  exact ⟨_,_,_,_,hM⟩

def second (c : K) (L : K[X]) := 3*L+3*C c^2

def third (c : K) (L : K[X]) := 6*C c*L+C c^3

def raw (A B F G H I N : K[X]) (j c : K) (L : K[X]) : Prop :=
  System A B F G H I N j (j*(3*c)) (C j*second c L) (C j*third c L)

omit [CharZero K] in
private theorem read_rows
    (hp : Bound (axis 0) P 2) (hq : Bound (axis 0) Q 5)
    (hs : jac P Q = MvPolynomial.C j*(x K^2+MvPolynomial.C c*x K+vertical L)^3) :
    raw (coeffX P 2) (coeffX Q 5) (coeffX P 1) (coeffX Q 4)
      (coeffX P 0) (coeffX Q 3) (coeffX Q 2) j c L := by
  obtain ⟨h₀,h₁,h₂,h₃,_⟩ := read_pile (P := P) (Q := Q)
    (C j*L^3) (3*C j*C c*L^2) (3*C j*(L^2+C c^2*L))
    (C j*third c L) (C j*second c L) (C (j*(3*c))) (C j) (by
      rw [hs,pile,second,third]
      norm_num [map_ofNat]
      ring)
  exact IntegralTwo.rows hp hq h₀ h₁ h₂ h₃

omit [CharZero K] in
theorem extract (h : QuadraticPair 2 5 P Q R J) :
    ∃ j c w d : K, j ≠ 0 ∧ w ≠ 0 ∧
      raw (coeffX P 2) (coeffX Q 5) (coeffX P 1) (coeffX Q 4)
        (coeffX P 0) (coeffX Q 3) (coeffX Q 2) j c (C w*X+C d) := by
  let a := R.coeff 0
  let b := R.coeff 1
  let r := R.coeff 2
  have hr : r ≠ 0 := by
    unfold r
    rw [← h.degree,coeff_natDegree,leadingCoeff_ne_zero]
    exact ne_zero_of_natDegree_gt (show 0 < R.natDegree by rw [h.degree];decide)
  have he : R = C a+C b*X+C r*X^2 := by
    conv_lhs => rw [R.as_sum_range_C_mul_X_pow,h.degree]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,mul_one,pow_one]
    rfl
  have hj := mul_ne_zero h.jn (pow_ne_zero 3 hr)
  refine ⟨_,b*r⁻¹,r⁻¹,a*r⁻¹,hj,inv_ne_zero hr,read_rows h.first.bound h.second.bound ?_⟩
  have hi : MvPolynomial.C r * (MvPolynomial.C r⁻¹ : Plane K) = 1 := by
    rw [← map_mul,mul_inv_cancel₀ hr,map_one]
  rw [h.source,he,map_mul,map_pow,mul_assoc,← mul_pow]
  congr 2
  simp only [map_add,map_mul,map_pow,along_X,along_C,vertical_X,vertical_C]
  linear_combination -(MvPolynomial.C b*x K+y K+MvPolynomial.C a)*hi

end J2.TwinQuint
