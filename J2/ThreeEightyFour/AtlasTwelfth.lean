module

public import J2.ThreeEightyFour.AtlasSiteOrders

/-! # Nonvanishing in the twelfth order at the double point -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

theorem no_seven (h : Bound light D (-7)) : Bound light D (-8) := by
  intro m hm
  have hh := h m hm
  rw [wt_inward] at hh ⊢
  omega

theorem Pieces.double_s_two (h : Pieces P Q S U V D z v d) (p : DoubleSite P Q H T z v) (hv : Bound light (subst H T V) (-10)) :
    Bound light (subst H T S) (-22) := by
  have he := h.cut.map (subst H T)
  rw [subst_x] at he
  exact stronger_s he p.chart.uniform p.first p.second (h.double_s p) hv
    (by decide) (by decide) (by decide)

theorem Pieces.axial_s_two (h : Pieces P Q S U V D z v d) (p : Axial P Q T z) (hv : Bound axisFour (subst (x K) T V) (-4)) :
    Bound axisFour (subst (x K) T S) (-8) := by
  have he := h.cut.map (subst (x K) T)
  rw [subst_x] at he
  exact stronger_s he p.chart.uniform p.first p.second (h.axial_s p) hv
    (by decide) (by decide) (by decide)

variable [CharZero K]

theorem Pieces.nonvanishing (h : Pieces P Q S U V D z v d) (p : DoubleSite P Q H T z v) (hv : Bound light (subst H T V) (-13)) : False := by
  have hs := h.double_s_two p (hv.mono (by decide))
  have he := h.cut.map (subst H T)
  rw [subst_x] at he
  have hu : Bound light (subst H T U) (-17) :=
    he.bound_u p.chart.uniform p.first hs (by decide)
  have hd : Bound light (subst H T D) (-8) := by
    apply no_seven
    have ht := (hu.pow 2).sub ((hs.mul hv).mono (by decide))
    rw [← map_pow,← map_mul,← map_sub,h.det,map_mul,map_pow,subst_x] at ht
    exact strip_factor (p.chart.uniform.pow 9) ht (by decide)
  have hu' : Bound light (subst H T U) (-18) := by
    have ht := (hs.mul hv).add ((p.chart.uniform.bound.pow 9).mul hd)
    rw [← show subst H T (x K^9*D) = H^9*subst H T D by rw [map_mul,map_pow,subst_x],
      ← map_mul,← map_add,
      ← h.det,add_sub_cancel, map_pow] at ht
    exact bound_power ht (by decide) (by decide)
  have hb : Bound light (subst H T (residueFour S U V D)) (-52) := by
    rw [residueFour,mul_assoc 12,mul_assoc 36]
    simp only [map_add,map_sub,map_pow,map_mul,map_ofNat,subst_x]
    refine (Bound.sub ?_ ?_).add ((p.chart.uniform.bound.pow 9).mul
      (show Bound light _ (-25) from Bound.sub ?_ ?_))
    · exact ((p.chart.bound _).mul (hu'.pow 3)).mono (by decide)
    · exact (p.chart.bound _).mul ((hs.pow 2).mul hd)
    · exact ((p.chart.bound _).mul (hv.pow 2)).mono (by decide)
    · exact ((p.chart.bound _).mul (hu'.mul hd)).mono (by decide)
  have hl : Bound light (subst H T (4*(Q^2-P^3))) (-133) := by
    rw [h.expansion,map_mul,map_pow,subst_x]
    exact (p.chart.uniform.bound.pow 27).mul hb
  rw [map_mul,map_ofNat,← map_ofNat (C : K →+* Plane K)] at hl
  exact absurd ((p.norm_top.C_mul (by norm_num : (4:K) ≠ 0)).le hl) (by decide)

end J2.ThreeEightyFour.Atlas
