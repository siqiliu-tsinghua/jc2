module

public import J2.SevenPairs.Weight

/-! # Three moments force the reduced error of the focused cube to have degree at most twenty-one -/

@[expose] public section
noncomputable section
namespace J2.SevenPairs
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {k D c m n i j l N : ℕ}

open Approx

theorem Stage.moment (s : Stage P Q a g) (h : Input P Q R f J a b) (hk : k ≤ 2)
    (ht : border T = stem a g) (he : lower P-T^3 = x K^3*W) :
    ∃ Z : K[X], (X^(2*k)*border W-stem a g^2*Z).natDegree ≤ 25 := by
  obtain ⟨S,hx,hy⟩ := s.forward h hk ht ⟨W,he⟩
  have hv : focus 1 2 (3*(2*k+1+14)) ((balanced k b)^3*P)-(balanced k b*T)^3 =
      x K^3*((balanced k b)^3*W) := by
    rw [s.weighted,mul_pow,← mul_sub,he,mul_left_comm]
  obtain ⟨V,hv',hd⟩ := window (M := 2*(2*k+1)+26) (by decide) (by omega)
    (by decide) (by decide) (h.starts k) (s.bound k b) (by omega) hx (by omega) hy
    (s.degree_weight ht k b) (balanced_axis k b T 3) hv (by omega)
  obtain ⟨Z,hZ⟩ := (show X ∣ V from X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero,hv']))
  refine ⟨Z,?_⟩
  rw [map_mul,map_pow,border_balanced,map_mul,border_balanced,ht,hZ] at hd
  have hh :
      (X^(2*k+1))^3*border W-(X^(2*k+1)*stem a g)^(3-1)*(X*Z) =
        X^(2*(2*k+1)+1)*(X^(2*k)*border W-stem a g^2*Z) := by
    rw [pow_succ (X:K[X]) (2*(2*k+1)),pow_mul']
    ring
  rw [hh] at hd
  by_cases hn : X^(2*k)*border W-stem a g^2*Z = 0
  · rw [hn,natDegree_zero]; decide
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hn,natDegree_X_pow] at hd
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem three_moments (hg : g.natDegree = 28)
    (hs : ∀ k ≤ 2, ∃ Z : K[X], (X^(2*k)*f-g*Z).natDegree ≤ 25) :
    ∃ Z : K[X], (f-g*Z).natDegree ≤ 21 := by
  obtain ⟨Z,hZ⟩ := hs 0 (by decide)
  rw [mul_zero,pow_zero,one_mul] at hZ
  refine ⟨Z,?_⟩
  have hu (k : ℕ) (hk : k ≤ 2) : (X^(2*k)*(f-g*Z)).natDegree ≤ 25 := by
    induction k with
    | zero => simpa only [mul_zero,pow_zero,one_mul] using hZ
    | succ k ih =>
      obtain ⟨V,hv⟩ := hs _ hk
      have hd : (X^(2*(k+1))*(f-g*Z)).natDegree ≤ 27 := by
        rw [Nat.mul_succ,pow_add,mul_comm (X^(2*k)),mul_assoc]
        exact natDegree_mul_le.trans (by rw [natDegree_X_pow]; have := ih (by omega); omega)
      have he : X^(2*(k+1))*(f-g*Z) = X^(2*(k+1))*f-g*V := by
        apply sub_eq_zero.mp
        apply eq_zero_of_dvd_of_natDegree_lt (show g ∣ _ from ⟨V-X^(2*(k+1))*Z,by ring⟩)
        exact lt_of_le_of_lt (natDegree_sub_le _ _) (by omega)
      rwa [he]
  by_cases hn : f-g*Z = 0
  · rw [hn,natDegree_zero]; decide
  have hd := hu 2 le_rfl
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hn,natDegree_X_pow] at hd
  omega

theorem Stage.reduced (s : Stage P Q a g) (h : Input P Q R f J a b) (ho : Plain g) :
    ∃ T W, border T = stem a g ∧ lower P-T^3 = x K^3*W ∧ (border W).natDegree ≤ 21 := by
  obtain ⟨T,ht,W,he⟩ := s.cube ho
  obtain ⟨Z,hZ⟩ := three_moments (g := stem a g^2) (by rw [natDegree_pow,s.sd])
    (fun _ hk => s.moment h hk ht he)
  let U := MvPolynomial.C (3:K)⁻¹*vertical Z
  obtain ⟨V,hV,hv⟩ := correction T U (by decide : 0 < 3) 3
  have hu : border U = C (3:K)⁻¹*Z := by rw [show U = _ from rfl,map_mul,border_C,border_vertical]
  refine ⟨T+x K^3*U,W-V,?_,?_,?_⟩
  · simp [ht]
  · rw [hV,mul_sub,← he]; ring
  rw [map_sub,hv,ht,hu]
  have hc : (↑(3:ℕ):K[X])*C (3:K)⁻¹ = 1 := by
    rw [← C_eq_natCast,← map_mul]; norm_num
  rw [show (↑(3:ℕ):K[X])*stem a g^(3-1)*(C (3:K)⁻¹*Z) = stem a g^2*Z by
    linear_combination stem a g^2*Z*hc]
  exact hZ

end J2.SevenPairs
