module

public import J2.Sixteen380.Quadratic

/-! # Independence of the three reduced amplitudes under Frobenius -/

@[expose] public section
noncomputable section
namespace J2.Sixteen380
open Polynomial

namespace Orbit
variable {K : Type*} [Field K] [CharP K 157] {a b c x : K}

theorem Triple.independent {u v w : K} (h : Triple a b c)
    (hu : σ K u = u) (hv : σ K v = v) (hw : σ K w = w)
    (hn : u ≠ 0) (he : u*ampR a + v*ampR b + w*ampR c = 0) : False := by
  have hr (x : K) : σ K (ampR x) = ampR (σ K x) := by
    simp only [ampR,map_add,map_mul,map_pow,map_ofNat]
  have h₁ := congrArg (σ K) he
  simp only [map_add,map_mul,map_zero,hu,hv,hw,hr] at h₁
  have h₂ : u*ampR b + v*ampR c + w*ampR a = 0 ∧
      u*ampR c + v*ampR a + w*ampR b = 0 := by
    rcases h.cycle with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
    · rw [ha,hb,hc] at h₁
      exact ⟨h₁,by simpa only [map_add,map_mul,map_zero,hu,hv,hw,hr,ha,hb,hc]
        using congrArg (σ K) h₁⟩
    · rw [ha,hb,hc] at h₁
      exact ⟨by simpa only [map_add,map_mul,map_zero,hu,hv,hw,hr,ha,hb,hc]
        using congrArg (σ K) h₁,h₁⟩
  obtain ⟨ht,hd⟩ := h.nondegenerate
  have hs : u+v+w = 0 := by
    apply mul_left_cancel₀ ht
    linear_combination he + h₂.1 + h₂.2
  apply mul_ne_zero hn hd
  linear_combination ampR a*he + ampR b*h₂.1 + ampR c*h₂.2 -
    (ampR a*ampR b + ampR a*ampR c + ampR b*ampR c)*hs

open Good Check IsLocalRing
variable {E : Type*} [Field E] {A : ValuationSubring E} [CharP (ResidueField A) 157]
    {r s t d k : E} {i j l : ResidueField A}

theorem reduce_angle (h : Angle k) :
    ∃ y : ResidueField A, Red A k y ∧ Angle y := by
  apply Horner.reduce_root h
  change (↑(1638400000000000000000000000000000000000000000000000 : ℤ) : ResidueField A) + 0 * _ ≠ 0
  rw [zero_mul,add_zero]
  intro he
  norm_num at he
  rw [← Nat.cast_ofNat,CharP.cast_eq_zero_iff _ 157] at he
  revert he
  decide +kernel

theorem reduce_weight (h : Triple i j l) (hr : Red A r i) (hs : Red A s j)
    (ht : Red A t l) (hk : Angle k)
    (he : d^11*k*((r-s)*(r-t))^13 = r^20) :
    ∃ u, Red A d (u * ampR i) ∧ σ (ResidueField A) u = u ∧ u ≠ 0 := by
  obtain ⟨y,hy,ha⟩ := reduce_angle (A := A) hk
  have hy₀ := angle_ne ha
  have hi := h.root
  obtain ⟨hn,hg⟩ := hi.nonzero
  have hq := (hr.sub hs).mul (hr.sub ht)
  rw [← h.diff] at hq
  have hd : Red A (d^11) (y⁻¹*ampR i^11) := by
    apply (hr.pow 20).solve (hy.mul (hq.pow 13)) (mul_ne_zero hy₀ (pow_ne_zero 13 hg))
    · linear_combination he
    · calc
        _ = y*y⁻¹*(ampR i^11*deriv i^13) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hy₀,one_mul,hi.power]
  obtain ⟨v,hv,hp⟩ := hd.root (by decide)
  have he' : (v / ampR i)^11 = y⁻¹ := by
    rw [div_pow,hp,mul_div_cancel_right₀ _ (pow_ne_zero 11 hn)]
  refine ⟨v / ampR i,by rwa [div_mul_cancel₀ _ hn],?_,?_⟩
  · exact fixed (by rw [inv_pow,angle_fixed ha]) he'
  intro hz
  rw [hz,zero_pow (by decide)] at he'
  exact inv_ne_zero hy₀ he'.symm

end Orbit

end J2.Sixteen380
