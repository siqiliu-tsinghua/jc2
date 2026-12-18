module

public import J2.RationalMinors.PowerCrossing
public import J2.RationalMinors.Initial
public import J2.ThreeThirtyFive.Ten
public import J2.Poles.Isolated

/-! # The moment with linear weight for P²/Q at two quintuple children -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixty
open Polynomial Residue Poles
open scoped Classical

open TwoTen.Ten
variable {K : Type*} [Field K] {P Q B H : Plane K} {z J a b v : K} {f : K[X]}
    {L : ℕ → K[X]} {i j : ℕ}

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

variable [CharZero K] [IsAlgClosed K]

private theorem ten_pair (h : Isolated 3 5 6 2 18 10 3 P Q f J)
    (t : Minors.Table Q (P^2) B 90 100 1 L)
    (hc : RationalMinors.Cap 90 240 3 6 100 1 L) : False := by
  obtain ⟨a,b,ha,s⟩ := ThreeThirtyFive.two_fives h.toFace h.root
  have hv (i j : ℕ) (hi : i ≤ 7) (hj : j ≤ 2) :
      Value Q (y K^j*P^2) 50 100 i ((L j).coeff i) := by
    obtain ⟨R,hr,he⟩ := t j hj
    have hx : AtIndex Q (y K^j*P^2) 90 100 i ((L j).coeff i) :=
      ⟨B,R,hr,by rw [← he,slice_coeff]⟩
    have hu : PowerSource Q (y K^j*P^2) 30 36 2 :=
      ⟨P,18,2,dvd_mul_left _ _,rfl,h.toFace.source.swap⟩
    exact MomentOrder.at_heavy (r := 5) (m := 18) hx hu one_ne_zero (by simpa using h.second)
      h.monic h.degree (by decide) (by decide) h.root (by decide) h.light
      (by decide) (by omega) (by omega)
  have hz (j : ℕ) (hj : j ≤ 2) : X^7 ∣ L j := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    have hw := hv i j hi.le hj
    rcases j with _|j
    · exact SevenGap.pair_early s ha (by omega : i ≤ 6) (by simpa using hw)
    exact earlier s ha (by omega) (by omega) hj hw
  have hh := hc.first_two (i := 7) (n := 2) (l := 10) (by decide) (by decide)
    (by decide) (by decide) (by decide) hz
  have hw := hv 7 1 le_rfl (by decide)
  rw [pow_one,hh.2] at hw
  exact s.distinguish ha (s.even (v := (L 0).coeff 7) (by simpa using hv 7 0 le_rfl (by decide)))
    (s.weighted hw) rfl

theorem highTen (g : Routed P Q H z 3 5 54 18 48 18 3 1 6 2 10 ⟨48,3,[]⟩) : False := by
  obtain ⟨U,V,J,A,D,h,hj,hu,hv⟩ := RationalMinors.profiles g.toBranch g.centered rfl (by decide)
  obtain ⟨B,L,t,_,hc⟩ := hv.pair hu hj.swap (p := 1) (by decide) (k := 2) (by decide)
    (e := 6) rfl (N := 100) (by decide) 1 (z^3)
  rw [pow_one] at t
  have hh := isolated g.toBranch (l := 3) (by decide) (by decide +kernel) (h.translate (z^3))
  exact ten_pair hh t hc

end J2.ThreeSixty
