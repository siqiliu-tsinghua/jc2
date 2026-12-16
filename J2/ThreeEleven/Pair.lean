module

public import J2.Cover.Orbit
public import J2.MomentOrder.Ceiling
public import J2.Poles.GroupMoments
public import J2.Residue.RootSum

/-! # Separating the even and odd moments of the two sevenfold points -/

@[expose] public section
noncomputable section
namespace J2.ThreeEleven.Seven
open Polynomial Residue Poles

open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R G : Plane K} {f : K[X]} {z J v a : K} {i j : ℕ}

structure Pair (f : K[X]) (a : K) : Prop where
  nz : a ≠ 0
  origin : 0 < f.rootMultiplicity 0
  heavy : ∀ t, t^2 = a^2 → f.rootMultiplicity t = 7
  other : ∀ t, t^2 ≠ a^2 → f.rootMultiplicity t ≤ 3

theorem light (h : Face 3 4 19 5 19 P Q f J) (hi : i ≤ 24)
    (hp : 0 < f.rootMultiplicity z) (hz : f.rootMultiplicity z ≤ 3)
    (hv : Value (center z P) (center z (G*Q)) (3*f.rootMultiplicity z) 192 i v) : v = 0 := by
  obtain ⟨_,_,ht,hq,hr⟩ := hv
  by_contra hn
  have hw := ht.power_weight (by omega) hq (by omega : i+2*(3*19) < 192)
    (hr.trans_ne hn) ((h.source.multiple G).centered z) (by omega)
  have := hw.trans (mul_le_mul_of_nonneg_right
    (by omega : (↑(3*19:ℕ):ℤ)+i-↑(4*19:ℕ) ≤ 5) (Int.natCast_nonneg _))
  omega

theorem early (h : Face 3 4 19 5 19 P Q f J) (s : Pair f a) (hi : i ≤ 21)
    (hw : AtIndex P (G*Q) (3*19) 192 i v) : v = 0 := by
  obtain ⟨w,he,hr⟩ := hw.root_sum (c := 1) (by rw [map_one,one_mul,h.first])
    one_ne_zero h.monic h.degree (by decide) (by decide) (by omega)
  rw [← he]
  refine Finset.sum_eq_zero fun t hm => ?_
  have hp := (GD.root_mem h.monic.ne_zero).mp hm
  have ht := hr t ((rootMultiplicity_pos h.monic.ne_zero).mp hp)
  by_cases hn : t^2 = a^2
  · have ho := s.heavy _ hn
    rw [ho] at ht
    exact weight_early (h.chart ho (by decide)) (a := 8) (b := 3)
      (by decide +kernel) (by decide) rfl (by omega) (by decide) ht
  exact light h (by omega) hp (s.other _ hn) ht

theorem global (h : Data 3 4 19 5 19 9 P Q R f J) (s : Pair f a)
    (hj : j ≤ 2) (hi : 20+j < i) : AtIndex P (y K^j*Q) (3*19) 192 i 0 := by
  have ht : AtIndex P (vertical (X^j)*Q) (3*19) 192 i 0 := by
    refine MomentOrder.top_test h.table (by decide) (by decide) h.source (by decide)
      (E' := 456) rfl (F' := 608) rfl (by decide) (natDegree_X_pow _) (monic_X.pow _)
      (by omega) ?_
    intro p hp l hl
    exact ⟨X^p,monic_X.pow _,natDegree_X_pow _,fun _ => early h.toFace s (by omega)⟩
  rwa [map_pow,vertical_X] at ht

omit [CharZero K] [IsAlgClosed K] in
theorem weighted (h : Cover.Character 7 2 76 Q) (j : ℕ) :
    Cover.Character 7 2 (7*j+76) (y K^j*Q) := by
  intro t ht
  have hh := h t ht
  have hn : t ≠ 0 := by rintro rfl; norm_num at ht
  rw [pow_add,mul_inv,← scale_product rfl,hh]
  rw [dilate,map_pow,subst_y,mul_pow,← map_pow,← pow_mul,← mul_assoc,← map_mul,
    inv_mul_cancel₀ (pow_ne_zero _ hn),map_one,one_mul]

theorem isolate (h : Data 3 4 19 5 19 9 P Q R f J) (s : Pair f a)
    (hp : Cover.Character 7 2 57 P) (hq : Cover.Character 7 2 76 Q)
    (hj : j ≤ 2) (hi : 20+j < i) (ht : i ≤ 24) (he : 57+i ≡ 7*j+76+7 [MOD 2]) :
    Vanishes (center a P) (center a (y K^j*Q)) 21 192 i := by
  obtain ⟨B,W,hb,hw⟩ := global h s hj hi
  have hf : border B = f^3 := hb.border_of_degree (by decide) (h.monic.pow 3)
    (by rw [natDegree_pow,h.degree]) one_ne_zero (by rw [map_one,one_mul,h.first])
  refine Cover.orbit_zero hb hf h.monic h.degree ((rootMultiplicity_pos h.monic.ne_zero).mp s.origin)
    (by decide) hp (weighted hq j) (by decide) (a := 1) (by decide) he (by decide)
    (by omega) s.nz (s.heavy _ rfl) s.heavy ?_ hw
  exact fun w hw hn _ => light h.toFace ht hw (s.other _ hn)

end J2.ThreeEleven.Seven
