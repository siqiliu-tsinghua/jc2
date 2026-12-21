module

public import J2.Pair400.Distant
public import J2.Transfer.Regular

/-! # 无穷远处分裂所需的两种整除条件不相容 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R S T H : Plane K}
    {a b c d e t z w J : K} {f g p q : K[X]} {i j m n l r s k : ℕ}

open MvPolynomial Light

private theorem no_half {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (hu : a < 8*b)
    (hd : 240*b-30*a ∣ a*15) : ¬ b ∣ 2*a := by
  rintro ⟨u,hu'⟩
  have hl : 0 < u := pos_of_mul_pos_right (by rw [← hu']; omega) hb.le
  have hg : u < 16 := lt_of_mul_lt_mul_left (by rw [← hu']; omega : b*u < b*16) hb.le
  have hv : 2*(16-u) ∣ u := by
    have he : 240*b-30*a = (b*15)*(16-u) := by linear_combination -15*hu'
    obtain ⟨v,hv⟩ := hd
    refine ⟨v,?_⟩
    apply mul_left_cancel₀ (show b*15 ≠ 0 by positivity)
    rw [he] at hv
    linear_combination 2*hv - 15*hu'
  interval_cases u <;> norm_num at hv

variable [CharZero K] [IsAlgClosed K]

theorem full_border
    (hj : localJac 240 320 P Q = MvPolynomial.C J*x K^560) (hn : J ≠ 0)
    (hd : (border P).natDegree = 30) : ∃ z : K, (border P).rootMultiplicity z = 30 := by
  by_contra! hh
  have h := outer_alternative (by rw [hd]; decide) hj hn (by decide) (by rw [hd]; decide)
    (by rw [hd]; exact hh)
  exact absurd h.1 (by decide)

theorem full_inner {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hu : a*30 < b*240)
    (hp : Bound (inward a b) P (-((a:ℤ)*30)))
    (hj : localJac 240 320 P Q = MvPolynomial.C J*x K^560) (hn : J ≠ 0)
    (hd : (col (front P 30 a b)).natDegree = 30)
    (hv : ∀ z : K, (15:ℤ) ∣ 4*((col (front P 30 a b)).rootMultiplicity z:ℤ)) :
    ∃ z : K, (col (front P 30 a b)).rootMultiplicity z = 30 := by
  let D := col (front P 30 a b)
  let M := ((b:ℤ)*240 + -((a:ℤ)*30)).toNat
  let N := ((b:ℤ)*320 + 0).toNat
  have hM : (b:ℤ)*240 + -((a:ℤ)*30) = M := (Int.toNat_of_nonneg (by omega)).symm
  have hN : (b:ℤ)*320 + 0 = N := (Int.toNat_of_nonneg (by omega)).symm
  have he := inward_source hp (Residue.nonpos Q a b) hj
  rw [hM,hN] at he
  have he' : (-(↑a*30:ℤ)+0+a+b*↑(560:ℕ)).toNat = (M:ℤ)+N+a := by omega
  have hD : border (reindex (inward a b) (-((a:ℤ)*30)) 1 P) = D := hp.border_reindex 1
  change D.natDegree = 30 at hd
  change ∀ z : K, (15:ℤ) ∣ 4*(D.rootMultiplicity z:ℤ) at hv
  change ∃ z : K, D.rootMultiplicity z = 30
  by_contra! hh
  have hb' : (0:ℤ) < b := by omega
  obtain ⟨_,z,hz,hv'⟩ := outer_alternative (by rw [hD,hd]; decide) he
    (mul_ne_zero (Int.cast_ne_zero.mpr hb'.ne') hn) (by omega)
    (by rw [hD,hd]; omega) (by rw [hD,hd]; exact hh)
  rw [hD] at hz hv'
  have ord (z : K) (hz : 0 < D.rootMultiplicity z) : D.rootMultiplicity z = 15 := by
    have := J2.order_le_degree D z
    have := hv z
    specialize hh z
    omega
  rw [ord z hz] at hv'
  have hx : ¬ inward a b 0 ∣ 2*inward a b 1 := by
    simp only [inward_zero,inward_one,neg_dvd,mul_neg,dvd_neg]
    apply no_half (by omega) hb' (by omega)
    convert hv' using 1 <;> omega
  have hg : Gaps 3 D := no_half_gap hx
  obtain ⟨w,_,hw,hw'⟩ := hg.order_at_zero (fun h => by rw [h,natDegree_zero] at hd; omega)
    (lt_of_le_of_ne (J2.order_le_degree _ _) (by rw [hd]; exact hh _))
  rw [ord w hw] at hw'
  omega

end J2.Pair400
