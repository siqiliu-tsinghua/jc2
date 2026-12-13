module

public import J2.GD.Flux.Cancel
public import J2.GD.Positive.Theta

/-! # The first correction to a positive clock with defect two -/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {E F D r l : ℕ} {P Q : Plane K}
  {p f U : Polynomial K} {J : K}

/-- The operator on the second row, with the factor D cleared. -/
def correction (r D : ℕ) (f U : Polynomial K) :=
  f^(r-1)*((D:Polynomial K)*f*derivative U-derivative f*U)

theorem first_primitive [IsAlgClosed K] (hf : f ≠ 0) (hr : 0 < r) (he : 1 < E)
    (hE : E = r*D) (hl : l+1 = E+F-1)
    (hb : border P = f^r) (hp : FirstOrder f (coeffX P 1) r) (hj : J ≠ 0)
    (hc : localJac E F P Q = MvPolynomial.C J*x K^l) :
    ∃ U : Polynomial K, coeffX P 1 = correction r D f U := by
  obtain ⟨t,S,_,h⟩ := inverseJet (Nat.zero_lt_of_lt he) hb (l+1)
  obtain ⟨W,hw⟩ := h.primitive hf (Nat.lt_succ_self _) hl hc
  obtain ⟨U,hU⟩ := primitive_clear hf (Nat.zero_lt_of_lt he) hr hp hw
  let b := ((E:K)-1)*J
  have hn : b ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast he.ne')) hj
  let a := (E:K)*r/b
  have ha : C b*C a = (E:Polynomial K)*r := by
    rw [← map_mul,show b*a = E*(r:K) by unfold a; field_simp,map_mul,map_natCast,map_natCast]
  have h₁ : C b = ((E:Polynomial K)-1)*C J := by simp [b]
  have h₂ : (E:Polynomial K) = r*(D:Polynomial K) := by exact_mod_cast hE
  refine ⟨C a*U,?_⟩
  apply mul_left_cancel₀ (C_ne_zero.mpr hn)
  rw [correction,derivative_mul,derivative_C,zero_mul,zero_add]
  rw [← h₁] at hU
  linear_combination -hU - f^(r-1)*((D:Polynomial K)*f*derivative U-derivative f*U)*ha +
    (E:Polynomial K)*f^(r-1)*f*derivative U*h₂

theorem correction_degree (hf : f ≠ 0) (hr : 0 < r)
    (he : p = correction r D f U) (hp : p.natDegree < r*f.natDegree) :
    U.natDegree ≤ 1 ∨ f.natDegree = D*U.natDegree := by
  by_cases hn : U.natDegree ≤ 1
  · exact .inl hn
  right
  by_contra hs
  have hu : U ≠ 0 := fun h => hn (by rw [h]; simp)
  obtain ⟨ht,ht'⟩ := theta_degree (m := 1) hf hu (n := D) (by simpa using hs)
  have hi : -(X*p) = f^(r-1)*theta 1 D f U := by
    rw [he,correction,theta_eq,Nat.cast_one]
    ring
  have hn' : p ≠ 0 := by
    intro hz
    exact mul_ne_zero (pow_ne_zero _ hf) ht (hi.symm.trans (by rw [hz,mul_zero,neg_zero]))
  have := congrArg natDegree hi
  rw [natDegree_neg,natDegree_mul X_ne_zero hn',natDegree_X,natDegree_mul
    (pow_ne_zero _ hf) ht,natDegree_pow,ht',Nat.sub_mul,one_mul] at this
  have := Nat.mul_le_mul_right f.natDegree hr
  omega

end J2.GD
