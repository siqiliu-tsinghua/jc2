module

public import J2.GD.Positive.Theta
public import J2.Minors.Reflect

/-! # The tenth degree difference at a thirteenfold pair -/

@[expose] public section
noncomputable section
namespace J2.DoubleThirteen
open Polynomial Residue
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L F D A W C₀ : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

open GD

variable [CharZero K]

theorem degree_ten (hf : f.natDegree = 14) (hg : g.natDegree = 21)
    (hs : (theta 3 2 f g).natDegree = 3)
    (hc : g.leadingCoeff^2 = a*f.leadingCoeff^3) :
    (g^2-C a*f^3).natDegree = 10 := by
  have hn : f ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < f.natDegree)
  have hm : g ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < g.natDegree)
  have ht : theta 3 2 f g ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < (theta 3 2 f g).natDegree)
  have he : theta 3 1 f (g^2-C a*f^3) = g*theta 3 2 f g := by
    simp only [theta_eq,derivative_sub,derivative_C_mul,derivative_pow]
    norm_num [map_ofNat]
    ring
  have hd : g^2-C a*f^3 ≠ 0 := by
    intro h
    apply mul_ne_zero hm ht
    rw [← he,h]
    simp [theta_eq]
  have h₁ : (g^2).natDegree = 42 := by rw [natDegree_pow,hg]
  have h₂ : (f^3).natDegree = 42 := by rw [natDegree_pow,hf]
  have h₃ : (g^2-C a*f^3).natDegree ≠ 42 := by
    intro h
    apply leadingCoeff_ne_zero.mpr hd
    rw [leadingCoeff,h,coeff_sub,coeff_C_mul,← h₁,coeff_natDegree,h₁,← h₂,coeff_natDegree,
      leadingCoeff_pow,leadingCoeff_pow,hc,sub_self]
  have hx := (theta_degree (m := 3) (n := 1) hn hd (by omega)).2
  rw [he,natDegree_mul hm ht] at hx
  omega

theorem normalize (hf : f.natDegree = 14) (hg : g.natDegree = 21)
    (hs : (theta 3 2 f g).natDegree = 3) :
    ∃ a : K, a ≠ 0 ∧ ((C a*g)^2-(C a*f)^3).natDegree = 10 := by
  have hn := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < f.natDegree))
  have hm := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < g.natDegree))
  let a := g.leadingCoeff^2 / f.leadingCoeff^3
  have ha : a ≠ 0 := div_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ hn)
  have hd := degree_ten hf hg hs (a := a) (div_mul_cancel₀ _ (pow_ne_zero 3 hn)).symm
  refine ⟨a,ha,?_⟩
  rw [show (C a*g)^2-(C a*f)^3 = C (a^2)*(g^2-C a*f^3) by rw [map_pow]; ring,
    natDegree_C_mul (pow_ne_zero 2 ha),hd]

end J2.DoubleThirteen
