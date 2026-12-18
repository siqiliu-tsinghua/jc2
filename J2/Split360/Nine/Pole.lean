module

public import J2.Split360.Nine.Board
public import J2.SevenGap.Ten
public import J2.Residue.Linear
public import J2.Residue.Prepare
public import J2.RationalMinors.Initial

/-! # The first two moments at a tenfold parent -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w e x₀ y₀ J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}
open TwoTen.Ten

omit [CharZero K] [IsAlgClosed K] in
private theorem start (s : Stage P Q a b) (ha : a ≠ 0)
    (hv : AtIndex (right Q) (y K*left P^2) 50 40 0 v) : v = 0 := by
  have hd : (border (right Q)).natDegree = 50 := by
    rw [s.second,natDegree_pow,TwoTen.Ten.pair,
      natDegree_C_mul (pow_ne_zero _ ha),natDegree_pow,
      natDegree_mul (monic_X_sub_C b).ne_zero (monic_X_add_C b).ne_zero,
      natDegree_X_sub_C,natDegree_X_add_C]
  obtain ⟨R,hr,he,hv⟩ := hv.read_zero (by decide) (by decide) hd
  have hw : border (right Q) ∣ border (y K*left P^2) := by
    rw [map_mul,map_pow,s.first,s.second,← pow_mul]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide)) _
  have hh : R = 0 := by
    by_contra hn
    have hm := natDegree_le_of_dvd ((dvd_sub_right hw).mp hv) hn
    rw [hd] at hm
    exact (not_lt_of_ge hm) ((natDegree_lt_iff_degree_lt hn).mpr hr)
  rw [hh,coeff_zero,← hd,coeff_natDegree] at he
  exact (mul_eq_zero.mp he.symm).resolve_right
    (leadingCoeff_ne_zero.mpr (by intro h; rw [h,natDegree_zero] at hd; omega))

omit [CharZero K] [IsAlgClosed K] in
private theorem earlier (s : Stage P Q a b) (ha : a ≠ 0) (hi : i ≤ 6) (hj : 1 ≤ j)
    (hj' : j ≤ 2) (hv : Value Q (y K^j*P^2) 50 100 i v) : v = 0 := by
  have hx : zoom 1 2 P = x K^30*left P := zoom_eq (m := 30) s.tie.first
  have hy : zoom 1 2 (y K) = x K*y K := by simp [zoom]
  have he : zoom 1 2 (y K^j*P^2) = x K^(j+60)*(y K^j*left P^2) := by
    rw [map_mul,map_pow,map_pow,hx,hy,mul_pow,mul_pow,← pow_mul,pow_add,mul_mul_mul_comm]
  by_contra hn
  have ht := hv.zoom_min hn (by decide) s.tie.ap s.tie.bp s.tie.second
    (show x K^(j+60) ∣ _ by rw [he]; exact dvd_mul_right _ _) (by omega)
  obtain rfl : i = 6 := by omega
  obtain rfl : j = 1 := by omega
  apply hn
  rw [pow_one] at he hv
  exact start s ha (hv.zoom_to (by decide) s.tie.ap s.tie.bp s.tie.second he rfl (by decide))

theorem center_value (h : Face 3 5 6 2 12 P Q (X^2*(X-C z)^10) J)
    (hz : z ≠ 0) (hi : i ≤ 7) (hx : AtIndex Q (G*P^2) 60 100 i v) :
    Value (center z Q) (center z G*center z P^2) 50 100 i v := by
  have hj : PowerSource Q (G*P^2) 30 36 2 := ⟨P,18,2,dvd_mul_left _ _,rfl,h.source.swap⟩
  have hb : border Q = C (1:K)*((X-C z)^50*(X-C 0)^10) := by
    rw [h.second,map_one,one_mul,map_zero,sub_zero,mul_pow,← pow_mul,← pow_mul,mul_comm]
  have hv := hx.only (k:=50) (l:=10) (by decide) (by decide) (by omega) one_ne_zero hz hb hj
    (by decide) (by omega)
  rwa [map_mul,map_pow] at hv

theorem early (h : Face 3 5 6 2 12 P Q (X^2*(X-C z)^10) J)
    (hz : z ≠ 0) (hi : i ≤ 6) (hj : j ≤ 1)
    (hx : AtIndex Q (y K^j*P^2) 60 100 i v) : v = 0 := by
  have hc := h.translate z
  rw [mul_comp,pow_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,mul_comm] at hc
  obtain ⟨b,hs⟩ := stage_face hc hz
  have hv := center_value h hz (by omega) hx
  interval_cases j
  · simp only [pow_zero,map_one,one_mul] at hv
    exact SevenGap.pair_early hs hz hi hv
  rw [pow_one,show center z (y K) = y K+MvPolynomial.C z from subst_y _ _] at hv
  obtain ⟨B,R,hR,_⟩ := prepared (by rw [h.second];exact h.monic.pow _ : (border Q).Monic)
    (by rw [h.second,natDegree_pow,h.degree] : (border Q).natDegree=60)
    (by decide) (by decide : 0 < 100) (1*P^2)
  have hw := center_value h hz (by omega : i ≤ 7)
    (show AtIndex Q (1*P^2) 60 100 i (entry R i 59) from ⟨B,R,hR,rfl⟩)
  rw [map_one,one_mul] at hw
  have hw' := SevenGap.pair_early hs hz hi hw
  have ht := hv.add (hw.pad (-z) 0)
  simp only [pow_zero,one_mul,hw',mul_zero,add_zero,map_neg,add_mul,neg_mul,
    add_neg_cancel_right] at ht
  exact earlier hs hz hi (by decide : 1 ≤ 1) (by decide) (by rwa [pow_one])

theorem linear (h : Face 3 5 6 2 12 P Q (X^2*(X-C z)^10) J) (hz : z ≠ 0)
    (h₀ : AtIndex Q (y K^0*P^2) 60 100 7 0)
    (h₁ : AtIndex Q (y K^1*P^2) 60 100 7 0) : False := by
  have hc := h.translate z
  rw [mul_comp,pow_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,mul_comm] at hc
  obtain ⟨b,hs⟩ := stage_face hc hz
  have hv := (center_value h hz le_rfl h₁).add ((center_value h hz le_rfl h₀).pad (-z) 0)
  have hu : center z (y K) = y K+MvPolynomial.C z := by simp [center]
  simp only [pow_zero,pow_one,one_mul,map_one,hu,mul_zero,add_zero,map_neg,add_mul,neg_mul,
    add_neg_cancel_right] at hv
  apply TwoForty.Five.children hs hz (G:=y K) _ hv
  exact MomentLead.y ..

end J2.Split360.Nine
