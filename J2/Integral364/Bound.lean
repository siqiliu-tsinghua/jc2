module

public import J2.Integral364.Energy

/-! # Recovering the cubic quotient without division by the characteristic -/

@[expose] public section
noncomputable section
namespace J2.Integral364
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q R H G U V : Plane K}
    {A B T f g F S L D M N W : K[X]} {a b c d k l z u v w t J m n r : K} {i j : ℕ}
open GD

theorem low_tail (ha : A.natDegree = 9) (hb : B.natDegree = 12)
    (hma : A.Monic) (hmb : B.Monic) (hw : W.natDegree ≤ 7) (he : B = T*A+W)
    (hp : (A^4-B^3).natDegree ≤ 16) :
    T.natDegree = 3 ∧ T.Monic ∧ (A-T^3).natDegree ≤ 4 := by
  have hn := hma.ne_zero
  have ht : (T*A).natDegree = 12 := by
    rw [show T*A = B-W by rw [he,add_sub_cancel_right],
      natDegree_sub_eq_left_of_natDegree_lt (by omega),hb]
  have hnt : T ≠ 0 := by intro hh; rw [hh,zero_mul,natDegree_zero] at ht; contradiction
  rw [natDegree_mul hnt hn] at ht
  have hd : T.natDegree = 3 := by omega
  have hm : T.Monic := by
    have hu : (T*A).Monic := by
      rw [show T*A = B-W by rw [he,add_sub_cancel_right],Monic,
        leadingCoeff_sub_of_degree_lt (degree_lt_degree (by omega : W.natDegree < B.natDegree))]
      exact hmb
    rw [Monic,leadingCoeff_mul,hma.leadingCoeff,mul_one] at hu
    exact hu
  refine ⟨hd,hm,?_⟩
  have hs : ((A-T^3)*A^3).natDegree ≤ 31 := by
    rw [show (A-T^3)*A^3 = (A^4-B^3)+W*(B^2+B*(T*A)+(T*A)^2) by rw [he]; ring]
    exact (natDegree_add_le ..).trans (max_le (by omega) (by compute_degree!; omega))
  by_cases hz : A-T^3 = 0
  · simp [hz]
  rw [natDegree_mul hz (pow_ne_zero _ hn),natDegree_pow] at hs
  omega

theorem join_bound (ht : T.natDegree = 3) (hl : L.natDegree ≤ 4) (hm : M.natDegree ≤ 2)
    (hc : (2*L^2-T^2*M).natDegree ≤ 5) :
    (729*(T^3+L)^4-joined T L M^3).natDegree ≤ 23 := by
  rw [remainder_rows]
  have hr : (upperRows T L M).natDegree ≤ 14 := by
    unfold upperRows
    refine (natDegree_sub_le ..).trans (max_le ((natDegree_add_le ..).trans
      (max_le (natDegree_mul_le.trans (Nat.add_le_add ?_ hc)) ?_)) ?_) <;>
      compute_degree! <;> omega
  exact (natDegree_add_le ..).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add (by rw [natDegree_pow,ht]) hr))
    (by compute_degree!; omega))

end J2.Integral364
