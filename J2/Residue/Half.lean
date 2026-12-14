module

public import J2.Residue.WeightedDirection
public import J2.Residue.SingleSeries

/-! # A uniform half-slope estimate at light horizontal points -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue

variable {K : Type*} [Field K] {P Q R G T : Plane K} {L : Polynomial K} {z : K}
    {m p r s A b M : ℕ}

theorem Horizontal.right_orders (h : Horizontal P Q T r s A b) :
    slice Q (s*b) ≠ 0 ∧ (slice Q (s*b)).natDegree = s*A ∧
    ∀ z : K, (slice Q (s*b)).rootMultiplicity z = s*(row T).rootMultiplicity z := by
  obtain ⟨_,β,_,hb,_,he⟩ := h.powers
  have hs : slice Q (s*b) = C β*(row T)^s := by
    change row (stripe Q (s*b)) = _
    rw [he,map_mul,row_C,map_pow]
  have hn := mul_ne_zero (C_ne_zero.mpr hb) (pow_ne_zero s h.ne)
  rw [hs]
  exact ⟨hn,by rw [natDegree_mul (C_ne_zero.mpr hb) (pow_ne_zero s h.ne),natDegree_C,
    natDegree_pow,h.degree,zero_add],fun z => by rw [rootMultiplicity_mul hn,
      rootMultiplicity_C,order_pow h.ne,zero_add]⟩

variable [CharZero K] [IsAlgClosed K]

/-- At a point of mass strictly below half the height the first side has
slope at most one half. The negative clock gives this without a case split
over its possible labels. -/
theorem Segment.half {u v a d l g : ℕ} (h : Segment P r M b a d u v l)
    (hk : MinBad P Q) (hd : DegreeData P.totalDegree Q.totalDegree g r s)
    (hl : 2*M < b) : 2*u ≤ v := by
  obtain ⟨_,_,hw,_⟩ := h.negative_data hk hd (by omega)
  by_contra! hn
  have hu := h.up'
  have h₁ : (v:ℤ) ≤ 2*(u:ℤ)-1 := by omega
  have h₂ : (u:ℤ)*b-v*M+M < b := by omega
  have h₃ := mul_le_mul_of_nonneg_right h₁ (Int.natCast_nonneg M)
  have h₄ := mul_nonneg (show (0:ℤ) ≤ u-1 by omega) (show (0:ℤ) ≤ b-2*M by omega)
  have : (0:ℤ) < 0 := by linear_combination h₂ + h₃ + h₄
  omega

theorem Horizontal.half (h : Horizontal P Q T r s A b)
    (hl : 2*(row T).rootMultiplicity z < b) :
    Bound (dir (-2) 1) (translateX z Q)
      (↑(s*b:ℕ)-2*(slice Q (s*b)).rootMultiplicity z) := by
  rw [h.right_orders.2.2]
  have n := h.translate z
  have hy := n.minimal.horizontal_right n.right
  by_cases hp : 0 < (row T).rootMultiplicity z
  · obtain ⟨_,_,hh⟩ := Opposite.first_slope n.minimal n.data.left_pos hp
      (n.minimal.horizontal n.left) (h.bottom z)
    obtain ⟨u,v,hc,hs⟩ := Opposite.primitive hh
    obtain ⟨_,_,_,he⟩ := hs.segment hc n.minimal n.data
    have ht := he.half n.minimal n.data hl
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hw,_⟩ := hs.mother n.minimal n.data
    intro i hi
    have h₁ := hw.bound i hi
    have h₂ := hy.bound i hi
    rw [wt_mixed] at h₁
    rw [wt_axis,Nat.cast_mul] at h₂
    rw [wt_dir,Nat.cast_mul,Nat.cast_mul]
    apply le_of_mul_le_mul_left _ hs.vp
    have h₃ := mul_le_mul_of_nonneg_left h₂ (show (0:ℤ) ≤ v-2*u by omega)
    linear_combination 2*h₁+h₃
  rw [Nat.eq_zero_of_not_pos hp,mul_zero,Nat.cast_zero,mul_zero,sub_zero]
  intro i hi
  have hh := hy.bound i hi
  rw [wt_axis] at hh
  rw [wt_dir]
  omega

theorem Residue.Fraction.finite_weight (h : Fraction P (G*Q^p) m L R)
    (hp : Bound (axis 1) P m) (hj : Keller (translateX z P) (translateX z Q))
    (hg : Bound (axis 1) G 1) (hpow : 0 < p)
    (ha : slice P m ≠ 0) (hr : slice R (m-1) ≠ 0)
    (hz : 2*(slice P m).rootMultiplicity z < m)
    (hw : Bound (dir (-2) 1) (translateX z P) ((m:ℤ)-2*(slice P m).rootMultiplicity z)) :
    L.rootMultiplicity z+(slice P m).rootMultiplicity z ≤ (slice R (m-1)).rootMultiplicity z := by
  let l := (slice P m).rootMultiplicity z
  have h' : Fraction (translateX z P) (translateX z G*(translateX z Q)^p) m
      (L.comp (X+C z)) (translateX z R) := by
    obtain ⟨D,hD⟩ := h.data
    refine ⟨h.low.translateX_y z,translateX z D,?_⟩
    rw [← translateX_along,← map_pow,← map_mul,← map_mul,hD,map_add,map_mul]
  have coeff (U : Plane K) (n : ℕ) (hn : slice U n ≠ 0) :
      (slice (translateX z U) n).coeff ((slice U n).rootMultiplicity z) ≠ 0 := by
    rw [slice_translateX,rootMultiplicity_eq_natTrailingDegree]
    exact fun ht => hn (comp_X_add_C_eq_zero_iff.mp (trailingCoeff_eq_zero.mp ht))
  have hL : Bound (dir (-2) 1) (along (L.comp (X+C z))) (-2*L.rootMultiplicity z) := by
    intro i hi
    have h₁ := along_finite L z 0 i hi
    have h₂ := along_bound _ i hi
    rw [wt_axis] at h₂
    rw [wt_dir] at h₁ ⊢
    omega
  have hG : Bound (dir (-2) 1) (translateX z G) 1 := by
    intro i hi
    have h₁ := hg.translateX_y z i hi
    rw [wt_axis] at h₁
    rw [wt_dir]
    omega
  obtain ⟨V,B,W,i,N,F,hv,hs,hi,he,hb⟩ := h'.weighted_direction
    (hp.translateX_y z) (by omega) hw (by decide) (j := l) (by dsimp [l]; ring)
    (coeff _ _ ha) hL (coeff _ _ hr) hj (by omega) hG hpow
  have h₃ := hv.power_global (by omega) hi he
    (show PowerSource _ _ _ (F*p) _ from ⟨_,_,p,dvd_mul_left _ _,rfl,hs⟩)
    (by norm_num)
  by_contra! hn
  norm_num at hb
  have h₄ := mul_nonpos_of_nonpos_of_nonneg
    (show ((m:ℤ)-2*(slice P m).rootMultiplicity z).toNat+(i:ℤ)-↑(F*p:ℕ) ≤ 0 by omega)
    (Int.natCast_nonneg m)
  omega

theorem Horizontal.only_weight (h : Horizontal P Q T r s A b)
    (hs : ∀ t : K, t ≠ 0 → 2*(row T).rootMultiplicity t < b)
    (hr : Fraction Q (G*P^p) (s*b) L R) (ha : L ≠ 0)
    (hg : Bound (axis 1) G 1) (hpow : 0 < p) :
    ∃ k : ℕ, L*slice Q (s*b) ∣ slice R (s*b-1)*X^k := by
  obtain ⟨hp,_,ho⟩ := h.right_orders
  have hd := mul_ne_zero ha hp
  let k := (L*slice Q (s*b)).rootMultiplicity 0
  refine ⟨k,?_⟩
  by_cases hn : slice R (s*b-1) = 0
  · rw [hn,zero_mul]; exact dvd_zero _
  apply GD.dvd_of_orders hd
  intro t
  rw [rootMultiplicity_mul (mul_ne_zero hn (pow_ne_zero _ X_ne_zero))]
  by_cases he : t = 0
  · rw [he,order_pow X_ne_zero,simple_order (f := (X:Polynomial K)) (by simp) (by simp),mul_one]
    exact Nat.le_add_left _ _
  rw [rootMultiplicity_mul hd]
  have hb := hs t he
  have ht := hr.finite_weight (h.minimal.horizontal_right h.right).bound
    (h.translate t).minimal.keller.swap hg hpow hp hn (by
      rw [ho,mul_left_comm]; exact Nat.mul_lt_mul_of_pos_left hb h.data.right_pos) (h.half hb)
  exact ht.trans (Nat.le_add_right _ _)

end J2
