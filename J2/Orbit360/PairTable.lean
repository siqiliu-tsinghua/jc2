module

public import J2.Orbit360.Twelve
public import J2.Orbit360.QuintMoment
public import J2.Poles.Three

/-! # The moments of the swapped square on the degree-twelve column -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]} {α β γ δ c₀ z₁ : K} {S W : Plane K}



namespace Quint

structure Column (P Q : Plane K) (f : K[X]) (J : K) : Prop extends
    Face 3 5 12 5 12 P Q f J where
  first' : Level (dir 1 1) P 36
  second' : Level (dir 1 1) Q 60
  fixed : f.rootMultiplicity 0 = 2

namespace Column
variable [CharZero K] [IsAlgClosed K] (h : Column P Q f J)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem tab (hg : Bound (dir 1 1) G d) :
    ∃ R, Table Q (G*P^2) R 60 (d+72) 1 := by
  have hm : MonicY Q 60 := ⟨h.second'.axis_of_level (by decide),
    Double.monic_slice (n := 5) (m := 12) (γ := 1) h.second' h.second h.monic h.degree⟩
  refine table hm (by decide) (by decide) h.second' ((hg.mul (h.first'.pow 2)).mono ?_)
  simp [dir]

theorem test_one (hg : Bound (dir 1 1) G d) (hz : z ≠ 0) (hk : f.rootMultiplicity z = 5)
    (he : i = d+14) (hd : d ≤ 2)
    (hs : ∀ t, t ≠ z → 2 < f.rootMultiplicity t → f.rootMultiplicity t = 5 ∧
      Silent Q (G*P^2) 5 5 512 i t) :
    Value (center z Q) (center z (G*P^2)) 25 512 i 0 := by
  obtain ⟨R,ht⟩ := h.tab hg
  refine single ht h.second h.monic h.degree hz h.fixed hk (by decide) (by decide)
    (by omega) (by omega) ?_
  intro t hn hu
  rcases le_or_gt (f.rootMultiplicity t) 2 with h₁|h₁
  · rintro v ⟨_,_,hr,hc,hh⟩
    by_contra hw
    have hsource := h.source.swap
    norm_num only [Nat.cast_ofNat,Nat.reduceMul] at hsource
    have hs' : PowerSource Q (G*P^2) 60 72 5 :=
      ⟨P,36,2,dvd_mul_left _ _,rfl,hsource⟩
    have h₂ := hr.power_weight (by omega) hc (by omega : i+2*60 < 512) (hh.trans_ne hw)
      (hs'.centered t) (by omega)
    have h₃ := mul_le_mul_of_nonneg_right (show (↑(60:ℕ):ℤ)+i-↑(72:ℕ) ≤ 4 by omega)
      (Int.natCast_nonneg (5*f.rootMultiplicity t))
    omega
  obtain ⟨ht',h₁'⟩ := hs t hn h₁
  rwa [ht']

omit [CharZero K] in
theorem test_zero (hg : Bound (dir 1 1) G 4)
    (hz : z ≠ 0) (hb : b ≠ 0) (he : z ≠ b)
    (hk : f.rootMultiplicity z = 5) (hl : f.rootMultiplicity b = 5)
    (hs : Silent Q (G*P^2) 5 5 512 18 z) (hs' : Silent Q (G*P^2) 5 5 512 18 b) :
    Value Q (G*P^2) 10 512 18 0 := by
  obtain ⟨R,ht⟩ := h.tab (d := 4) hg
  have hx : entry R 18 59 = 0 := by
    by_contra hh
    have hw := ht.numerator _ (MvPolynomial.mem_support_iff.mpr hh)
    rw [wt_dir,idx_left,idx_right] at hw
    omega
  obtain ⟨g,U,V,v,hm,hd,hn,hf,hw,hu,hv,h₁⟩ :=
    (ht.forward 512).at_root h.second h.monic h.degree h.fixed
      (by decide) (by decide) (by decide) (by decide : 18 < 512)
  have h₂ : entry V 18 (5*(12-2)-1) = 0 := by
    by_contra hh
    obtain ⟨t,k,B,W,hp,_,h₁,h₂,h₃,h₄,h₅⟩ := hw.local_pole (by decide)
      (by decide : 18 < 512) hh
    rw [hu,order_pow hm.ne_zero] at h₁
    have ht' : t ≠ 0 := by rintro rfl; rw [rootMultiplicity_eq_zero hn] at h₁; omega
    have hr : f.rootMultiplicity t = g.rootMultiplicity t := by
      rw [hf,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hm.ne_zero),
        rootMultiplicity_eq_zero (by simp [IsRoot,ht']),zero_add]
    rw [← hr] at h₁
    have hh' := (rootMultiplicity_pos h.monic.ne_zero).mp (by omega : 0 < f.rootMultiplicity t)
    rw [IsRoot,three_exact h.monic h.degree hz hb he h.fixed hk hl] at hh'
    simp [ht',sub_eq_zero] at hh'
    rcases hh' with rfl|rfl
    · rw [hk] at h₁
      subst k
      exact h₅ (hs _ ⟨_,_,h₃,h₄,rfl⟩)
    rw [hl] at h₁
    subst k
    exact h₅ (hs' _ ⟨_,_,h₃,h₄,rfl⟩)
  rw [h₂,add_zero] at h₁
  have hv' : v = 0 := h₁.symm.trans hx
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply,hv'] using hv

end Column
end Quint

end J2.Orbit360
