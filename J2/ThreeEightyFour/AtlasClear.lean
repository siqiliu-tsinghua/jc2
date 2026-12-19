module

public import J2.ThreeEightyFour.AtlasQuint

/-! # Bounds in the quotient coordinates from the finite-axis estimate -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles TwoRoots

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ}

theorem at_first {w : Weight} {d : ℤ} {L : Type*} [Field L]
    (h : Bound w P d) (f : K →+* L) {a : L} (ha : a ≠ 0) (b : L) :
    atPair f a b (reindex w d 0 P) =
      a^d * atPair f (a^(-w 0)*b) (a^(-w 1)) P := by
  rw [P.as_sum,map_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have he : a^(d-wt w m).toNat = a^d*((a^(-w 0))^(m 0)*(a^(-w 1))^(m 1)) := by
    rw [← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr (h m hm)),
      ← zpow_natCast _ (m 0),← zpow_natCast _ (m 1),← zpow_mul,← zpow_mul,
      ← zpow_add₀ ha,← zpow_add₀ ha]
    congr 1
    rw [wt_pair]
    ring
  rw [reindex_term,monomial_pair,map_mul,map_mul,map_pow,map_pow,at_C,at_x,at_y,
    map_mul,map_mul,map_pow,map_pow,at_C,at_x,at_y,mul_pow,he]
  ring

theorem at_recast {F : Type*} [Field F] {E : ℕ}
    (ht : Bound (dir 1 1) U m) (hl : Bound (inward 5 4) U (E-4*(m:ℤ)))
    (φ : K →+* F) {h l : F} (hh : h ≠ 0) (hl' : l ≠ 0) :
    atPair φ h l (recast m E U) =
      h^E * ((l/h^4)^m * atPair φ (h^4/l) (h^4/l*h) U) := by
  have hc := ht.reverse_slope hl
  rw [mul_one,show (4:ℤ)-5 = -1 by decide,show (4:ℤ)*m + (E-4*m) = E by ring] at hc
  rw [recast,at_first hc _ hh,dir_zero,dir_one,neg_neg,zpow_one,zpow_natCast,
    show h^(-(4:ℤ))*l = l/h^4 by rw [zpow_neg]; norm_num; ring]
  rw [at_reindex ht _ (div_ne_zero hl' (pow_ne_zero 4 hh)),dir_zero,dir_one,zpow_neg_one,
    inv_div,zpow_natCast]

theorem at_low {F : Type*} [Field F]
    (hp : U = subst (x K) (shiftY 1 c) (center a P))
    (φ : K →+* F) (h t : F) :
    atPair φ t (t*h) U = atPair φ t (φ a+t*(h+φ c)+φ b*t^2)
      (subst (x K) (shiftY 2 (-b)) P) := by
  rw [hp]
  simp only [center,shiftY,at_subst,at_x,at_y,map_add,map_mul,map_pow,at_C,map_neg,pow_one]
  congr 2
  ring

theorem quint_ratio (ha : a ≠ 0) (b c z w : K) :
    let l := embed K (quint a b c z w)
    let h := embed K (x K)
    base K a + (h^4/l)*(h+base K c) + base K b*(h^4/l)^2 =
      embed K (num a b c z w) / embed K (quint a b c z w^2) := by
  have hn := (map_ne_zero_iff _ (inj K)).mpr (quint_top ha b c z w).nonzero
  dsimp only [base,RingHom.comp_apply]
  rw [← quint_eq ha]
  simp only [map_add,map_mul,map_pow]
  field_simp

theorem recast_bound {E : ℕ} (ha : a ≠ 0) (z w : K)
    (h : TwentyEightEnd.Side 4 1 m b P)
    (hp : U = subst (x K) (shiftY 1 c) (center a P))
    (hl : Bound (inward 5 4) U (E-4*(m:ℤ))) :
    Bound (dir 1 1) (subst (x K) (quint a b c z w) (recast m E U)) E := by
  have ht : Bound (dir 1 1) U m := by rw [hp]; exact shifted_level h.top a c
  have hL := quint_top ha b c z w
  have hX := tx K
  have hn := (map_ne_zero_iff _ (inj K)).mpr hL.nonzero
  apply RatBound.poly
  rw [map_subst,at_recast ht hl _ (sx_ne K) hn,at_low (b := b) hp,quint_ratio ha]
  have hx : RatBound (dir 1 1) (embed K (x K)^4 / embed K (quint a b c z w)) (-1) :=
    ((RatBound.of_poly hX.bound).pow 4).div hL
  have hy : RatBound (dir 1 1) (embed K (num a b c z w) / embed K (quint a b c z w^2)) (-4) :=
    (RatBound.of_poly (num_bound b c a z w)).div (hL.pow 2)
  have hv := RatBound.subst h.low hx hy
  have hm : RatBound (dir 1 1) (embed K (quint a b c z w) / embed K (x K)^4) 1 := by
    rw [← map_pow]
    exact (RatBound.of_poly hL.bound).div (hX.pow 4)
  exact (((RatBound.of_poly hX.bound).pow E).mul ((hm.pow m).mul hv)).mono (by simp)

end J2.ThreeEightyFour.Atlas
