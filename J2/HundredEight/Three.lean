module

public import J2.HundredEight.Slopes
public import J2.NinetyNine.SixEnd

/-!
# Three simple poles at the (30,6) crossing

At order eight the normalized defect yields 3 f W' - 4 W f' = 4J.
The vanishing residue makes W constant modulo the cubic f, which
would force f' to be constant as well.
-/

@[expose] public section
noncomputable section
namespace J2.HundredEight
open Residue NinetyNine

variable {K : Type*} [Field K] [CharZero K] {P Q B R H : Plane K}
  {J α β z : K} {f D r W : Polynomial K}

namespace Three
open Polynomial

theorem impossible (hd : f.natDegree = 3) (hj : J ≠ 0)
    (he : 3*f*derivative W-4*W*derivative f = C (4*J))
    (hdv : f ∣ W+12*D^2) (hl : D.natDegree ≤ 0) : False := by
  obtain ⟨L,hL⟩ := hdv
  have hv : f ∣ C (4*J)-48*D^2*derivative f := by
    refine ⟨3*derivative W-4*L*derivative f,?_⟩
    linear_combination -he - 4*derivative f*hL
  have h₀ : C (4*J) ≠ 0 := C_ne_zero.mpr (mul_ne_zero (by norm_num) hj)
  have ht : (48*D^2*derivative f).natDegree ≤ 2 := by
    apply natDegree_mul_le.trans
    rw [← map_ofNat (C : K →+* Polynomial K),natDegree_C_mul (by norm_num),
      natDegree_pow,natDegree_derivative,hd]; omega
  have hh : C (4*J) = 48*D^2*derivative f := by
    by_contra hn
    have hu := (natDegree_le_of_dvd hv (sub_ne_zero.mpr hn)).trans (natDegree_sub_le _ _)
    rw [hd,natDegree_C] at hu
    omega
  have hn := hh ▸ h₀
  have hu := (congrArg natDegree hh).symm
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    natDegree_C,natDegree_derivative,hd] at hu
  omega

omit [CharZero K] in
theorem short (h : r.degree < 6) (he : ∀ j, r.coeff j = entry (zoom 3 2 R) 31 j*α)
    (hr : entry R 8 5 = 0) : r.natDegree ≤ 3 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases hle : 6 ≤ j
  · exact (degree_lt_iff_coeff_zero r 6).mp h j hle
  rw [he]
  interval_cases j
  · rw [entry_zoom_zero _ (by decide : 0 < 2) (by decide),zero_mul]
  · rw [show (31:ℕ) = 2*8+3*5 from rfl,entry_zoom 3 (by decide : 0 < 2),hr,zero_mul]

variable [IsAlgClosed K]

theorem output (h : Six.Frame 8 P Q f J) :
    ∃ L T : Plane K, ∃ A W U : Polynomial K,
      Q-P*L = x K^4*T ∧ 2*border T = f*A ∧ W = 4*f*U-3*A^2 ∧
      3*f*derivative W-4*W*derivative f = C (4*J) := by
  have h₁ := h.next (by decide) (by decide) h.initial
  obtain ⟨a,h',h₃⟩ := h.third (by decide) (h.next (by decide) (by decide) h₁)
  have h₄ := h'.next (by decide) (by decide) h₃
  obtain ⟨b,h'',h₆⟩ := h'.sixth (by decide) (h'.next (by decide) (by decide) h₄)
  obtain ⟨Z,hZ⟩ := h''.next (by decide) (by decide) h₆
  obtain ⟨S,A,hs,ha⟩ := Double.lift h''.square hZ (by decide : 1 ≤ 4) le_rfl
  obtain ⟨T,ht,hT,U,hU⟩ := Double.second (Z := Z) h''.square (by decide) hs ha (by rw [hZ,← pow_mul])
  refine ⟨MvPolynomial.C a*x K^3+S,T-x K^2*MvPolynomial.C b*S,border A,_,U,?_,?_,rfl,?_⟩
  · linear_combination ht
  · rw [map_sub,map_mul,map_mul,map_pow,border_x,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_mul,
      sub_zero]; exact hT
  · have he := h''.last hZ hU
    norm_num only [Nat.cast_ofNat] at he
    linear_combination he

end Three
open MvPolynomial
variable [IsAlgClosed K]

theorem three_contradiction (hp : border P = Polynomial.C α*f^2)
    (hq : border Q = Polynomial.C β*f^3)
    (ha : α ≠ 0) (hb : β ≠ 0) (hf : f.Separable) (hd : f.natDegree = 3)
    (hj : localJac 6 9 P Q = C J*x K^8) (hn : J ≠ 0)
    (hw : Piece P (x K^27*Q) B (zoom 3 2 R) 6 40) (hr : entry R 8 5 = 0) :
    False := by
  have h : Six.Frame 8 (C α⁻¹*P) (C β⁻¹*Q) f (α⁻¹*β⁻¹*J) := by
    refine ⟨hf,by omega,?_,?_,mul_ne_zero (mul_ne_zero (inv_ne_zero ha) (inv_ne_zero hb)) hn,?_⟩
    · rw [map_mul,border_C,hp,← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul]
    · rw [map_mul,border_C,hq,← mul_assoc,← map_mul,inv_mul_cancel₀ hb,map_one,one_mul]
    · rw [localJac_scale,hj,← mul_assoc,← map_mul]
  obtain ⟨L,T,A,W,G,he,ht,hw',hclock⟩ := Three.output h
  have hβ : (C β:Plane K)*C β⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ hb,map_one]
  have hv : x K^27*Q-P*(x K^27*C β*C α⁻¹*L) = x K^31*(C β*T) := by
    linear_combination x K^27*C β*he - x K^27*Q*hβ
  have hd' : (border P).natDegree = 6 := by
    rw [hp,Polynomial.natDegree_C_mul ha,Polynomial.natDegree_pow,hd]
  have hn' : border P ≠ 0 := by rw [hp]; exact mul_ne_zero (Polynomial.C_ne_zero.mpr ha) (pow_ne_zero _ hf.ne_zero)
  obtain ⟨r,c,_,hdeg,hr',hdiv⟩ := hw.lead (by decide : 31 < 40) hd' hn' hv
  rw [hp,map_mul,border_C] at hdiv
  obtain ⟨D,hD,hwd⟩ := Six.short_remainder (n := 0) hf.ne_zero hd hb ht hw' hdiv (Three.short hdeg hr' hr)
  exact Three.impossible hd h.jn hclock hwd hD


theorem no_three (h : Double.Strip 6 5 6 3 7 P Q R f J) : False := by
  obtain ⟨U,V,H,hc,t,hh,hsep,hw'⟩ := three h
  obtain ⟨α,β,ha,hb',hu,hv⟩ := hh.powers
  obtain ⟨B,W,hp,hb,hr⟩ := hw'
  have hw := hp.zoom (by decide) hb (by decide : 0 < 3) (by decide : 0 < 2) t.first
    (by decide : 3*(2*3)+40 ≤ 2*40)
  have hq := t.second
  rw [← Nat.cast_mul] at hq
  rw [zoom_eq hq] at hw
  obtain ⟨J,hJ,hj⟩ := hc.equation
  have he := inward_source t.first t.second hj
  norm_num at hw he
  rw [← map_mul C] at he
  refine three_contradiction (α := α) (β := β) ?_ ?_ ha hb' hsep (hh.degree t.bp) he
    (mul_ne_zero (by norm_num) hJ) hw hr
  · have h₀ := t.first.border_reindex 1
    rw [show face _ _ _ = _ from hu,map_mul,map_pow,col_C] at h₀
    norm_num at h₀
    exact h₀
  · have h₀ := t.second.border_reindex 1
    rw [show face _ _ _ = _ from hv,map_mul,map_pow,col_C] at h₀
    norm_num at h₀
    exact h₀

theorem exclude30 (h : Branch P Q H z 36 2 3 30 6 6 1 6 5 3) : False := by
  have hz := h.col_zero
  obtain ⟨_,_,_,_,_,h'⟩ := Double.strip h (γ := 7) rfl (by decide) (by omega)
  exact no_three h'

end J2.HundredEight
