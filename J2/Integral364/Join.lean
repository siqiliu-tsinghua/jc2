module

public import J2.Integral364.Bound

/-! # Uniqueness of the degree twelve polynomial from the power difference -/

@[expose] public section
noncomputable section
namespace J2.Integral364
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharP K 19] {P Q R H G U V : Plane K}
    {A B T f g F S L D M N W : K[X]} {a b c d k l z u v w t J m n r : K} {i j : ℕ}
open GD

theorem unique_join (hb : B.natDegree = 12) (hm : B.Monic) (ht : T.natDegree = 3)
    (hu : T.Monic) (hl : L.natDegree ≤ 4) (hn : M.natDegree ≤ 2)
    (hc : (2*L^2-T^2*M).natDegree ≤ 5)
    (he : ((T^3+L)^4-B^3).natDegree ≤ 16) : joined T L M = 9*B := by
  let D := joined T L M-9*B
  have hcap : (T^4-B).natDegree ≤ 11 := by
    have hp : (T^4).natDegree = 12 := by rw [natDegree_pow,ht]
    have := degree_drop (d := 12) ((natDegree_sub_le (T^4) B).trans (by omega))
      (by rw [coeff_sub,← hb,coeff_natDegree,hm.leadingCoeff,hb,← hp,coeff_natDegree,
        (hu.pow 4).leadingCoeff,sub_self]) (by decide)
    omega
  have hd : D.natDegree ≤ 11 := by
    rw [show D = 9*(T^4-B)+(12*T*L+M) by unfold D joined; ring]
    exact (natDegree_add_le ..).trans (max_le
      (by rw [← map_ofNat C]; exact (natDegree_C_mul_le ..).trans hcap)
      (by compute_degree!; omega))
  have hi : (D*(243*B^2+27*B*D+D^2)).natDegree ≤ 23 := by
    rw [show D*(243*B^2+27*B*D+D^2) = 729*((T^3+L)^4-B^3)-
        (729*(T^3+L)^4-joined T L M^3) by unfold D; ring]
    exact (natDegree_sub_le ..).trans (max_le (by
      rw [← map_ofNat C]; exact (natDegree_C_mul_le ..).trans (by omega)) (join_bound ht hl hn hc))
  have hn₁ : (243*B^2+27*B*D+D^2).natDegree = 24 := by
    have hp : (243*B^2).natDegree = 24 := by
      have hz : (243:K) ≠ 0 := unit19 243 (by decide)
      rw [← map_ofNat C,natDegree_mul (C_ne_zero.mpr hz)
        (pow_ne_zero _ hm.ne_zero),natDegree_C,
        natDegree_pow,hb]
    have hq : (27*B*D+D^2).natDegree ≤ 23 := by compute_degree!; omega
    rw [add_assoc,natDegree_add_eq_left_of_natDegree_lt (by omega),hp]
  by_contra h
  rw [natDegree_mul (sub_ne_zero.mpr h) (ne_zero_of_natDegree_gt
    (show 0 < (243*B^2+27*B*D+D^2).natDegree by omega))] at hi
  omega

end J2.Integral364
