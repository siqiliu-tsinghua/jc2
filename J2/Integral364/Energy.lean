module

public import J2.Integral364.Special

/-! # The three upper rows of the difference of powers -/

@[expose] public section
noncomputable section
namespace J2.Integral364
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q R H G U V : Plane K}
    {A B T f g F S L D M N W : K[X]} {a b c d k l z u v w t J m n r : K} {i j : ℕ}
open GD

def joined (T L M : K[X]) := 9*T^4 + 12*T*L + M

def upperRows (T L M : K[X]) :=
  243*T^3*(2*L^2-T^2*M)+1188*L^3-648*T^2*L*M

theorem remainder_rows (T L M : K[X]) :
    729*(T^3+L)^4-joined T L M^3 = T^3*upperRows T L M +
      (729*L^4 - 27*T^4*M^2 - 432*T^2*L^2*M - 36*T*L*M^2 - M^3) := by
  unfold joined upperRows
  ring

theorem short_rows (hT : T.natDegree = 3) (hL : L.natDegree ≤ 4) (hM : M.natDegree ≤ 2)
    (h : (729*(T^3+L)^4-joined T L M^3).natDegree ≤ 16) :
    (upperRows T L M).natDegree ≤ 7 := by
  rw [remainder_rows] at h
  have hu : (T^3*upperRows T L M).natDegree ≤ 16 := by
    have hl : (729*L^4 - 27*T^4*M^2 - 432*T^2*L^2*M - 36*T*L*M^2 - M^3).natDegree ≤ 16 := by
      compute_degree!; omega
    simpa using (natDegree_sub_le ..).trans (max_le h hl)
  by_contra! hn
  rw [natDegree_mul (pow_ne_zero _ (ne_zero_of_natDegree_gt (show 0 < T.natDegree by omega)))
    (ne_zero_of_natDegree_gt (show 0 < (upperRows T L M).natDegree by omega)),natDegree_pow] at hu
  omega

theorem candidate (a b c k l m n r : K) :
    (2*(tail a b c k l m n r)^2-(cube a b c)^2*small k l m).natDegree ≤ 5 := by
  rw [show 2*(tail a b c k l m n r)^2-(cube a b c)^2*small k l m =
    4*cube a b c*((C k*X+C l)*quad m n r-C (k*m)*cube a b c)+2*(quad m n r)^2 by
      simp only [small,tail,quad,map_pow,map_mul,map_add,map_ofNat]; ring]
  have hl : ((C k*X+C l)*quad m n r-C (k*m)*cube a b c).natDegree ≤ 2 := by
    rw [show (C k*X+C l)*quad m n r-C (k*m)*cube a b c =
      quad (k*n+l*m-k*m*a) (k*r+l*n-k*m*b) (l*r-k*m*c) by
        simp only [quad,cube,map_sub,map_mul,map_add]; ring]
    unfold quad
    compute_degree
  have ht : (cube a b c).natDegree ≤ 3 := by unfold cube; compute_degree
  have hq : (quad m n r).natDegree ≤ 2 := by unfold quad; compute_degree
  exact (natDegree_add_le ..).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add
    (show (4*cube a b c).natDegree ≤ 3 by compute_degree!) hl)) (by compute_degree!; omega))

end J2.Integral364

