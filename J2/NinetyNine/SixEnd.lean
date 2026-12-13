module

public import J2.NinetyNine.Slope
public import J2.NinetyNine.SixClock

/-! # Excluding the six-root alternative at the (24,9) crossing -/

@[expose] public section
noncomputable section
namespace J2.NinetyNine

open Residue
variable {K : Type*} [Field K] [CharZero K] {P Q R B V U : Plane K}
  {f r : Polynomial K} {α β J : K}

namespace Six
open Polynomial

theorem short_remainder {m n : ℕ} {A W T G : Polynomial K} (hf : f ≠ 0) (hd : f.natDegree = m)
    (hb : β ≠ 0) (ht : 2*T = f*A) (hw : W = 4*f*G-3*A^2)
    (hdiv : C α*f^2 ∣ C β*T-r) (hr : r.natDegree ≤ m+n) :
    ∃ D : Polynomial K, D.natDegree ≤ n ∧ f ∣ W+12*D^2 := by
  obtain ⟨L,hL⟩ := hdiv
  have ha : 2*r = f*(C β*A-2*C α*f*L) := by linear_combination C β*ht - 2*hL
  have htwo : (2:Polynomial K)*C ((2:K)⁻¹) = 1 := by
    rw [← map_ofNat (C : K →+* Polynomial K) 2,← map_mul,mul_inv_cancel₀ (by norm_num),map_one]
  obtain ⟨D,hD⟩ : f ∣ r := by
    refine ⟨C ((2:K)⁻¹)*(C β*A-2*C α*f*L),?_⟩
    linear_combination C ((2:K)⁻¹)*ha - r*htwo
  have hdeg : D.natDegree ≤ n := by
    by_cases he : D = 0
    · simp [he]
    rw [hD,natDegree_mul hf he,hd] at hr
    omega
  rw [hD] at ha
  have h₀ : C β*A - 2*D = f*(2*C α*L) := by
    apply mul_left_cancel₀ hf
    linear_combination -ha
  have h₁ : A-2*(C β⁻¹*D) = f*(C β⁻¹*(2*C α*L)) := by
    have hi : C β⁻¹*C β = 1 := by rw [← map_mul,inv_mul_cancel₀ hb,map_one]
    linear_combination C β⁻¹*h₀ - A*hi
  refine ⟨C β⁻¹*D,by rw [natDegree_C_mul (inv_ne_zero hb)]; exact hdeg,
    4*G-3*(A+2*(C β⁻¹*D))*(C β⁻¹*(2*C α*L)),?_⟩
  linear_combination hw - 3*(A+2*(C β⁻¹*D))*h₁

omit [CharZero K] in
theorem small_degree (h : r.degree < 12) (he : ∀ j, r.coeff j = entry (zoom 1 3 R) 23 j*α)
    (hr : entry R 4 11 = 0) : r.natDegree ≤ 8 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_cases hle : 12 ≤ n
  · exact (degree_lt_iff_coeff_zero r 12).mp h n hle
  rw [he]
  interval_cases n
  · rw [entry_zoom_zero _ (by decide : 0 < 3) (by decide),zero_mul]
  · rw [entry_zoom_zero _ (by decide : 0 < 3) (by decide),zero_mul]
  · rw [show (23:ℕ) = 3*4+1*11 from rfl,entry_zoom 1 (by decide : 0 < 3),hr,zero_mul]

end Six

open MvPolynomial
variable [IsAlgClosed K]

theorem six_contradiction (hp : border P = Polynomial.C α*f^2)
    (hq : border Q = Polynomial.C β*f^3)
    (ha : α ≠ 0) (hb : β ≠ 0) (hf : f.Separable) (hd : f.natDegree = 6)
    (hj : localJac 6 9 P Q = C J*x K^10) (hn : J ≠ 0)
    (hw : Piece P (x K^18*Q) B (zoom 1 3 R) 12 30) (hr : entry R 4 11 = 0) :
    False := by
  have h : Six.Frame 10 (C α⁻¹*P) (C β⁻¹*Q) f (α⁻¹*β⁻¹*J) := by
    refine ⟨hf,by omega,?_,?_,mul_ne_zero (mul_ne_zero (inv_ne_zero ha) (inv_ne_zero hb)) hn,?_⟩
    · rw [map_mul,border_C,hp,← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul]
    · rw [map_mul,border_C,hq,← mul_assoc,← map_mul,inv_mul_cancel₀ hb,map_one,one_mul]
    · rw [localJac_scale,hj,← mul_assoc,← map_mul]
  obtain ⟨L,T,A,W,G,he,ht,hw',hclock⟩ := h.output
  have hβ : (C β:Plane K)*C β⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ hb,map_one]
  have hv : x K^18*Q-P*(x K^18*C β*C α⁻¹*L) = x K^23*(C β*T) := by
    linear_combination x K^18*C β*he - x K^18*Q*hβ
  have hd' : (border P).natDegree = 12 := by
    rw [hp,Polynomial.natDegree_C_mul ha,Polynomial.natDegree_pow,hd]
  have hn' : border P ≠ 0 := by rw [hp]; exact mul_ne_zero (Polynomial.C_ne_zero.mpr ha) (pow_ne_zero _ hf.ne_zero)
  obtain ⟨r,c,_,hdeg,hr',hdiv⟩ := hw.lead (by decide : 23 < 30) hd' hn' hv
  rw [hp,map_mul,border_C] at hdiv
  obtain ⟨D,hD,hwd⟩ := Six.short_remainder (n := 2) hf.ne_zero hd hb ht hw' hdiv (Six.small_degree hdeg hr' hr)
  exact Six.impossible hf.ne_zero hd h.jn hclock hwd hD

theorem Cluster.no_six (h : Cluster 6 P Q R f J) : False := by
  obtain ⟨B,W,hp,hb,hr⟩ := h.focus (by decide) (by decide) (by decide : 4 ≤ 4) h.fourth
  obtain ⟨H,hh,hsep⟩ := h.split_six
  obtain ⟨α,β,ha,hb',hu,hv⟩ := hh.powers
  have t := h.six.1
  have hw := hp.zoom (by decide) hb (by decide : 0 < 1) (by decide : 0 < 3) t.first
    (by decide : 1*(2*6)+30 ≤ 3*30)
  have hq := t.second
  rw [← Nat.cast_mul] at hq
  rw [zoom_eq hq] at hw
  have he := inward_source t.first t.second (show localJac 6 9 P Q = C J*x K^13 from h.equation)
  norm_num at hw he
  rw [← map_mul C] at he
  refine six_contradiction (α := α) (β := β) ?_ ?_ ha hb' hsep (hh.degree t.bp) he
    (mul_ne_zero (by norm_num) h.jn) hw hr
  · have h₀ := t.first.border_reindex 1
    rw [show face _ _ _ = _ from hu,map_mul,map_pow,col_C] at h₀
    norm_num at h₀
    exact h₀
  · have h₀ := t.second.border_reindex 1
    rw [show face _ _ _ = _ from hv,map_mul,map_pow,col_C] at h₀
    norm_num at h₀
    exact h₀

theorem Data.no_six (h : Data 6 P Q R f J) : False := h.cluster.no_six

end J2.NinetyNine
