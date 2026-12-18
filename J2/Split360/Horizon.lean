module

public import J2.Split360.Child
public import J2.Split360.Degree
public import J2.Approx.DoubleTerm
public import J2.GD.Flux.Transport

/-! # Orders along the true horizontal parent of five conjugates -/

@[expose] public section
noncomputable section
namespace J2.Split360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w e x₀ y₀ J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}
open Cluster

def Z (P : Plane K) := quad (coeffX P 0) (coeffX P 1) (coeffX P 2)
def U4 (P : Plane K) := fourth (coeffX P 0) (coeffX P 1) (coeffX P 2) (coeffX P 3) (coeffX P 4)

omit [CharZero K] [IsAlgClosed K] in
theorem centered (P : Plane K) (t : K) :
    Z (center t P) = (Z P).comp (X+C t) ∧
    U4 (center t P) = (U4 P).comp (X+C t) := by
  norm_num [Z,U4,border_center,coeffX_center,quad,fourth,mul_comp,sub_comp,pow_comp,add_comp,ofNat_comp]

omit [CharZero K] [IsAlgClosed K] in
theorem orders (h : Bound (inward m n) P (-((m:ℤ)*k)))
    (he' : n*i+m*l < m*k+m) :
    X^l ∣ coeffX P i := by
  refine X_pow_dvd_iff.mpr fun t ht => ?_
  rw [coeffX_coeff]
  by_contra hv
  have hh := h _ (MvPolynomial.mem_support_iff.mpr hv)
  rw [wt_inward,idx_left,idx_right,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul] at hh
  have h' := Nat.mul_le_mul_left m (show t+1 ≤ l by omega)
  rw [Nat.mul_succ] at h'
  omega

omit [CharZero K] in
theorem orbit (hm : f.Monic) (ho : Orbits f L 5 0) (hl : Opposite.masses L = [7]) :
    ∃ z : K, f^3 = expand K 5 ((X+C z)^21) := by
  have hL : L.Monic := by
    rw [ho.split,pow_zero,one_mul] at hm
    rw [Monic,leadingCoeff_expand ho.pp] at hm
    exact hm
  obtain ⟨u,_,hu⟩ := (Opposite.masses_mem L).mp (show 7 ∈ Opposite.masses L by rw [hl];simp)
  have he : L = (X-C u)^7 := eq_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C u).pow 7)
    hL (by rw [← hu]; exact pow_rootMultiplicity_dvd _ _) (by
      rw [← Opposite.masses_total,hl,natDegree_pow,natDegree_X_sub_C];decide)
  exact ⟨-u,by rw [ho.split,pow_zero,one_mul,he,← map_pow,← pow_mul,map_neg,sub_eq_add_neg]⟩

omit [CharZero K] [IsAlgClosed K] in
theorem leading (h : Bound (inward ↑(2:ℕ) ↑(5:ℕ)) P (-((↑(2:ℕ):ℤ)*↑(3*35:ℕ))))
    (he : initialCol P 2 5 (3*35) = C a*expand K 5 ((X+C b)^21))
    (hk : j = k*5) (hi : 5*i+2*j = 2*(3*35)) :
    (coeffX P i).coeff j = a*(b^(21-k)*(Nat.choose 21 k:K)) := by
  rw [coeffX_coeff,← h.initial_entry (by decide) hi,he,coeff_C_mul,hk,
    coeff_expand_mul (by decide),coeff_X_add_C_pow]

end J2.Split360
