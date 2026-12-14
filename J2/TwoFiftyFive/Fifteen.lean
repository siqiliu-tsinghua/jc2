module

public import J2.Poles.PowerMoments
public import J2.Poles.GroupMoments
public import J2.Poles.Angle

/-! # Five double-root moments and two triple-root moments at degree fifteen -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive
open Polynomial Residue Poles

open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R G : Plane K} {f : Polynomial K} {z J v : K} {i : ℕ}

abbrev Fifteen (P Q R : Plane K) (f : Polynomial K) (J : K) :=
  Data 2 3 5 4 15 1 P Q R f J

theorem simple_early_face (h : Face 2 3 5 4 15 P Q f J) (hi : i ≤ 7)
    (hv : Value (center z P) (center z (G*Q)) (2*1) 128 i v) : v = 0 := by
  obtain ⟨_,_,hp,hq,hr⟩ := hv
  by_contra hn
  have := hp.power_weight (by decide) hq (by omega : i+2*(2*5) < 128)
    (hr.trans_ne hn) ((h.source.multiple G).centered z) (by decide)
  omega

theorem fifteen_two_of_tests {l : ℕ} (h : Face 2 3 5 4 15 P Q f J)
    (ht : ∀ z, f.rootMultiplicity z ≤ 2)
    (hw : ∀ j < l, Test P Q (2*15) 128 7 j) : PowerMoments f 2 3 l := by
  have h₀ (z : K) (hz : 0 < f.rootMultiplicity z) (hn : f.rootMultiplicity z ≠ 2)
      (G : Plane K) (v : K)
      (hv : Value (center z P) (center z (G*Q)) (2*f.rootMultiplicity z) 128 7 v) :
      v = 0 := by
    rw [show f.rootMultiplicity z = 1 by have := ht z; omega] at hv
    exact simple_early_face h le_rfl hv
  obtain ⟨w,hm,hl⟩ := h.group_moments (a := 7) (b := 3) (k := 2) (i := 7) (N := 128)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    rfl rfl (by decide) hw h₀
  refine ⟨-((3:K)*J)/9,w,div_ne_zero (neg_ne_zero.mpr
    (mul_ne_zero (by norm_num) h.jn)) (by norm_num),hm,fun z hz => ?_⟩
  have ho := (mem_group (by decide : 0 < 2)).mp hz
  obtain ⟨F,hf,hF⟩ := order_factor h.monic.ne_zero z
  rw [ho] at hf
  obtain ⟨A,B,T,he,hd,hr,hdiv⟩ := (h.chart ho (by decide)).contribution
    h.first h.second (h.centered z) (a := 7) (b := 3) (d := 1)
    (by decide +kernel) (by decide) rfl rfl (by decide) rfl (by decide) hf (hl z hz)
  rw [amplitude_factor hf,eq_div_iff (by norm_num : (9:K) ≠ 0)]
  have h₁ := he.double hF hd hr hdiv
  norm_num at h₁
  linear_combination h₁

theorem fifteen_three_of_tests {l : ℕ} (h : Face 2 3 5 4 15 P Q f J)
    (ht : ∀ z, f.rootMultiplicity z ≤ 3)
    (hw : ∀ j < l, Test P Q (2*15) 128 6 j) : PowerMoments f 3 7 l := by
  have h₀ (z : K) (hz : 0 < f.rootMultiplicity z) (hn : f.rootMultiplicity z ≠ 3)
      (G : Plane K) (v : K)
      (hv : Value (center z P) (center z (G*Q)) (2*f.rootMultiplicity z) 128 6 v) :
      v = 0 := by
    by_cases he : f.rootMultiplicity z = 2
    · rw [he] at hv
      exact weight_early (h.chart he (by decide)) (a := 7) (b := 3)
        (by decide +kernel) (by decide) rfl (by decide) (by decide) hv
    rw [show f.rootMultiplicity z = 1 by have := ht z; omega] at hv
    exact simple_early_face h (by decide) hv
  obtain ⟨w,hm,hl⟩ := h.group_moments (a := 3) (b := 2) (k := 3) (i := 6) (N := 128)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    rfl rfl (by decide) hw h₀
  refine ⟨3*(2*J)^2/196,w,div_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero _ (mul_ne_zero (by norm_num) h.jn))) (by norm_num),hm,fun z hz => ?_⟩
  have ho := (mem_group (by decide : 0 < 3)).mp hz
  obtain ⟨F,hf,hF⟩ := order_factor h.monic.ne_zero z
  rw [ho] at hf
  obtain ⟨A,B,T,he,hd,hr,hdiv⟩ := (h.chart ho (by decide)).contribution
    h.first h.second (h.centered z) (a := 3) (b := 2) (d := 1)
    (by decide +kernel) (by decide) rfl rfl (by decide) rfl (by decide) hf (hl z hz)
  rw [amplitude_factor hf,eq_div_iff (by norm_num : (196:K) ≠ 0)]
  have h₁ := he.triple hF (by norm_num [h.jn]) hd hr hdiv
  norm_num at h₁
  linear_combination h₁

theorem simple_early (h : Fifteen P Q R f J) (hi : i ≤ 7)
    (hv : Value (center z P) (center z (G*Q)) (2*1) 128 i v) : v = 0 :=
  simple_early_face h.toFace hi hv

theorem fifteen_two (h : Fifteen P Q R f J) (hs : TripleFourSide P 30 10)
    (ht : ∀ z, f.rootMultiplicity z ≤ 2) : PowerMoments f 2 3 5 := by
  have hw (j : ℕ) (hj : j < 5) : Test P Q (2*15) 128 7 j :=
    triple_tests h.table h.source (by decide) (by decide) rfl rfl (q := 5) rfl
      (by decide) hs (h := 2) (by decide) (by omega) 128
  exact fifteen_two_of_tests h.toFace ht hw

theorem fifteen_three (h : Fifteen P Q R f J) (hs : TripleFourSide P 30 10)
    (ht : ∀ z, f.rootMultiplicity z ≤ 3) : PowerMoments f 3 7 2 := by
  have hw (j : ℕ) (hj : j < 2) : Test P Q (2*15) 128 6 j :=
    triple_tests h.table h.source (by decide) (by decide) rfl rfl (q := 5) rfl
      (by decide) hs (h := 1) (by decide) (by omega) 128
  exact fifteen_three_of_tests h.toFace ht hw

end J2.TwoFiftyFive
