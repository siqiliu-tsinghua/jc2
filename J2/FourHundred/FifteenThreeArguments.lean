module

public import J2.FourHundred.FifteenThreeEvaluate

/-! # Identifying the parameters of the exchanged pair at the outer point -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

open TwoRoots

def displacement (a b c : K) : K[X] := C a*X^3+C b*X^2+C c*X

theorem OuterShift.evaluate {W : Plane K} (h : OuterShift U V W a b z) (P : Plane K) :
    let s := embed K (x K)
    atPair (base K) (embed K U/s^5) (embed K W/s^4)
      (translateY (displacement a b z) P) =
    atPair (base K) (embed K U/s^5) (embed K V/s^15) P := by
  intro s
  rw [translateY,at_subst,at_x,map_add,at_y]
  congr 2
  have hs : s ≠ 0 := sx_ne K
  have he := congrArg (embed K) h.relation
  simp only [map_sub,map_mul,map_pow] at he
  simp only [displacement,map_add,map_mul,map_pow,along_C,along_X,at_C,at_x]
  change embed K W/s^4+(embed K (MvPolynomial.C a)*(embed K U/s^5)^3+
    embed K (MvPolynomial.C b)*(embed K U/s^5)^2+
    embed K (MvPolynomial.C z)*(embed K U/s^5)) = _
  field_simp
  dsimp only [s]
  linear_combination -he

theorem eval_parameter (hg : g.natDegree ≤ 3) (f : K[X])
    (hz : embed K (outerArc f) ≠ 0) :
    let s := embed K (x K)
    let Z := embed K (outerArc f)
    atPair (base K) (s^5*Z)⁻¹ (embed K (firstOuter f g)/s^5) (parameter g) = (s^25*Z)⁻¹ := by
  intro s Z
  have hs : s ≠ 0 := sx_ne K
  have hn : Z ≠ 0 := hz
  have c (v : K) : embed K (MvPolynomial.C v) = base K v := rfl
  rw [parameter,congrArg (along (K:=K)) (four_terms hg)]
  simp only [map_add,map_mul,map_pow,along_C,along_X,at_C,at_x,at_y,firstOuter,
    cofactor,map_sub,c]
  dsimp only [Z,s] at hs hn ⊢
  field_simp
  ring

theorem OuterShift.argument {W : Plane K} (h : OuterShift (firstOuter f g)
    (secondOuter f g) W a b z) :
    let s := embed K (x K)
    let Z := embed K (outerArc f)
    let A := embed K (firstOuter f g)/s^5
    let B := embed K (secondOuter f g)/s^15
    A ≠ 0 ∧ Z ≠ 0 ∧ B/A^2 = (s^5*Z)⁻¹ := by
  intro s Z A B
  have hs : s ≠ 0 := sx_ne K
  obtain ⟨t,ht,he⟩ := h.input
  have hh : firstOuter f g ≠ 0 := by
    intro hn
    rw [hn,map_zero] at he
    exact ht (C_injective (by rw [← he,map_zero]))
  have hu := (map_ne_zero_iff _ (inj K)).mpr hh
  have hc : Z*embed K (cofactor g (outerArc f)) ≠ 0 := by
    rw [firstOuter,map_mul] at hu
    exact hu
  have hz := left_ne_zero_of_mul hc
  have hx := right_ne_zero_of_mul hc
  refine ⟨div_ne_zero hu (pow_ne_zero _ hs),hz,?_⟩
  dsimp only [A,B,firstOuter,secondOuter]
  rw [map_mul,map_pow,map_mul]
  dsimp only [Z] at hz ⊢
  field_simp

end J2.FourHundred.FifteenThree
