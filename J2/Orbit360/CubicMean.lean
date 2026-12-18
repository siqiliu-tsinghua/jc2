module

public import J2.Orbit360.Mean

/-! # The cubic expression for the central first variation -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}


open ClockReduction
open scoped Classical
variable {γ δ : K} {u : Finset K}

def mean (A L : K[X]) : K[X] :=
  3*A^2*(X*A*derivative L-(10*A+2*X*derivative A)*L)

variable [CharZero K]

theorem double_zero (hA : A.eval 0 ≠ 0) {N : K[X]}
    (hd : X^9 ∣ 3*(X^4*A)*((X^4*A)*derivative N-3*derivative (X^4*A)*N)) :
    X^2 ∣ N := by
  obtain ⟨W,hW⟩ := hd
  have he : 3*A*(X*A*derivative N-(12*A+3*X*derivative A)*N) = X^2*W := by
    apply mul_left_cancel₀ (pow_ne_zero 7 (X_ne_zero (R := K)))
    norm_num [derivative_mul,derivative_pow,map_ofNat] at hW
    linear_combination hW
  have hn : N.eval 0 = 0 := by
    have hu := congrArg (eval 0) he
    simp [hA] at hu
    exact hu
  obtain ⟨N',hs⟩ : X ∣ N := X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero])
  have he' : 3*A*(X*A*derivative N'-(11*A+3*X*derivative A)*N') = X*W := by
    apply mul_left_cancel₀ X_ne_zero
    rw [hs,derivative_mul,derivative_X] at he
    linear_combination he
  have ht : X ∣ N' := by
    have hu := congrArg (eval 0) he'
    rw [X_dvd_iff,coeff_zero_eq_eval_zero]
    simpa [hA] using hu
  rw [hs,sq]
  exact mul_dvd_mul_left _ ht

variable [IsAlgClosed K]

theorem Octic.mean (h : Octic P Q f J γ δ) (hm : Mixed f) (hs : Satellites f u) :
    ∃ L : K[X], L.natDegree ≤ 3 ∧
      coeffX P 1 = X^9*mean (sites u id) L := by
  obtain ⟨N,hN,hp⟩ := h.primitive hm
  obtain ⟨M,hM⟩ : X^2 ∣ N := by
    apply double_zero hs.unit
    rw [← hs.factor,← hp]
    refine X_pow_dvd_iff.mpr fun j hj => ?_
    rw [coeffX_coeff]
    by_contra hn
    have ht := (h.central hm).1.first _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_inward,idx_left,idx_right] at ht
    omega
  obtain ⟨B,hb,_⟩ := h.first_mean hm
  have he : f*derivative N-3*derivative f*N = f*B := by
    apply mul_left_cancel₀ (mul_ne_zero (show (3:K[X]) ≠ 0 by norm_num) h.monic.ne_zero)
    linear_combination hb-hp
  have hd : sites u id ∣ M := by
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj hn
      exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn))
    intro i hi
    have hz : i ≠ 0 := fun he => hs.nz (he ▸ hi)
    have hd := (TwoHundred.simple_top (α := 1)
      (show border P = C 1*f^3 by rw [h.first,map_one,one_mul]) (hs.order i hi)).2
    have hy : f.eval i = 0 :=
      (rootMultiplicity_pos h.monic.ne_zero).mp (by rw [hs.order i hi]; decide)
    apply dvd_iff_isRoot.mpr
    have hx := congrArg (eval i) he
    simpa [IsRoot,hM,hy,hz,hd] using hx
  obtain ⟨L,hL⟩ := hd
  refine ⟨L,?_,?_⟩
  · by_cases hl : L = 0
    · simp [hl]
    rw [hM,hL,← mul_assoc,natDegree_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero)
      (sites_monic _ _).ne_zero) hl,natDegree_mul (pow_ne_zero _ X_ne_zero)
      (sites_monic _ _).ne_zero,natDegree_X_pow,sites_degree,hs.count] at hN
    omega
  rw [hp,hs.factor,hM,hL]
  norm_num [derivative_mul,derivative_pow,map_ofNat,Orbit360.mean]
  ring

end J2.Orbit360
