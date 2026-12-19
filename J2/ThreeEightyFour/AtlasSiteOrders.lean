module

public import J2.ThreeEightyFour.AtlasSites

/-! # Local orders of the square root and of the first two remainders -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

theorem Pieces.axial_s (h : Pieces P Q S U V D z v d) (p : Axial P Q T z) : Bound axisFour (subst (x K) T S) (-7) := by
  have he := h.cut.map (subst (x K) T)
  rw [subst_x] at he
  exact he.bound_s p.chart.uniform p.first p.second (p.chart.bound _) _ (by decide)
    (by decide) (by decide)

theorem Pieces.double_s (h : Pieces P Q S U V D z v d) (p : DoubleSite P Q H T z v) : Bound light (subst H T S) (-21) := by
  have he := h.cut.map (subst H T)
  rw [subst_x] at he
  exact he.bound_s p.chart.uniform p.first p.second (p.chart.bound _) _ (by decide)
    (by decide) (by decide)

variable [CharZero K]

theorem Pieces.axial_u (h : Pieces P Q S U V D z v d) (p : Axial P Q T z) : Bound axisFour (subst (x K) T U) (-5) := by
  have he := h.cut.map (subst (x K) T)
  rw [subst_x] at he
  exact he.bound_u p.chart.uniform p.first (h.axial_s p) (by decide)

theorem Pieces.axial_v (h : Pieces P Q S U V D z v d) (p : Axial P Q T z) : Bound axisFour (subst (x K) T V) (-3) := by
  have he := h.cut.map (subst (x K) T)
  rw [subst_x] at he
  exact he.bound_v p.chart.uniform p.first p.second (h.axial_s p) (by decide) (by decide)

theorem Pieces.double_u (h : Pieces P Q S U V D z v d) (p : DoubleSite P Q H T z v) : Bound light (subst H T U) (-15) := by
  have he := h.cut.map (subst H T)
  rw [subst_x] at he
  exact he.bound_u p.chart.uniform p.first (h.double_s p) (by decide)

theorem Pieces.double_v (h : Pieces P Q S U V D z v d) (p : DoubleSite P Q H T z v) : Bound light (subst H T V) (-9) := by
  have he := h.cut.map (subst H T)
  rw [subst_x] at he
  exact he.bound_v p.chart.uniform p.first p.second (h.double_s p) (by decide) (by decide)

omit [CharZero K] in
theorem stronger_s {ω : Weight} (hc : Cut H P Q S U V D)
    (hh : Top ω H u) (hp : Bound ω P A) (hq : Bound ω Q B)
    {l k : ℤ} (hs : Bound ω S (l+1)) (hv : Bound ω V k)
    (ha : A ≤ 2*l) (hb : B ≤ 3*l) (hk : 18*u+k < 3*(l+1)) :
    Bound ω S l := by
  have ht : Bound ω (S^3) (3*(l+1)-1) := by
    have he : S^3 = 3*(H^18*V)-2*Q+3*(S*P) := by linear_combination hc.second
    rw [he,← map_ofNat (C : K →+* Plane K) 3,← map_ofNat (C : K →+* Plane K) 2]
    refine (Bound.sub ?_ ?_).add ?_
    · exact (((hh.bound.pow 18).mul hv).C_mul _).mono (by omega)
    · exact (hq.C_mul _).mono (by omega)
    · exact ((hs.mul hp).C_mul _).mono (by omega)
  exact bound_power ht (by decide) (by omega)

end J2.ThreeEightyFour.Atlas
