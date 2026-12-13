module

public import J2.Eightfold.Obstruction
public import J2.NinetyNine.EightEntry

/-! # The order-three residue for a cluster with any number of light roots -/

@[expose] public section
noncomputable section
namespace J2.Eightfold.Column
open Residue Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R B : Plane K}
  {m : ℕ} {f : Polynomial K} {J : K}
  (h : Column P Q f J)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem source : Source P Q 6 9 2 := ⟨J,by norm_num; exact h.eqn⟩

theorem light_zero (hw : Piece P Q B R m 30) (hm : 0 < m) (hb : (border B).eval 0 ≠ 0) :
    entry R 3 (m-1) = 0 := by
  by_contra hn
  obtain ⟨z,l,U,V,hl,_,hz',hz,hv,hu,he⟩ := hw.local_pole hm (by decide : 3 < 30) hn
  have hne : z ≠ 0 := by
    intro hh
    rw [hh,rootMultiplicity_eq_zero hb] at hz'
    omega
  have hh := h.simple z hne
  rw [h.first,order_pow h.monic.ne_zero] at hz
  have ht := hv.power_weight hl hu (by decide : 3+2*6 < 30) he
    (h.source.single.centered z) (by omega)
  omega

theorem residue_of_piece (hw : Piece P Q B R m 30) (he : border B = border P)
    (hd : m = 2*f.natDegree) :
    entry R 3 (m-1) ≠ 0 := by
  obtain ⟨F,_,hpos,hf,_⟩ := h.family
  have hg := h.monic
  rw [hf] at hg
  have hfm := (monic_X_pow 8).of_mul_monic_left hg
  rw [hf,natDegree_mul (pow_ne_zero _ X_ne_zero) hfm.ne_zero,natDegree_X_pow] at hd
  have hc : IsCoprime (X^16) (F.poly^2) := by
    have hc := coprime_linear F.nz
    rw [map_zero,sub_zero] at hc
    exact hc.pow_left.pow_right
  rw [show m = 16+2*F.poly.natDegree by omega] at hw ⊢
  obtain ⟨B₁,B₂,R₁,R₂,hp,h₂,hb,e₂,hs⟩ := hw.split (by decide) (by omega)
    (monic_X_pow _) (natDegree_X_pow _) (hfm.pow 2) (natDegree_pow _ _)
    (by rw [he,h.first,hf,mul_pow,← pow_mul]) hc (by decide : 3 < 30)
  rw [hs,h.light_zero h₂ (by omega) (by rw [e₂,eval_pow]; exact pow_ne_zero _ F.nz),add_zero]
  have hc := h.chart
  have t := tie hc
  have hw' := hp.zoom (by decide) hb (by decide : 0 < 1) (by decide : 0 < 3) t.first
    (by decide : 1*(2*8)+30 ≤ 3*30)
  have hq := t.second
  rw [← Nat.cast_mul] at hq
  rw [zoom_eq hq] at hw'
  have he := inward_source t.first t.second h.eqn
  have hd := NinetyNine.degree_at_slope (by decide : 0 < 3) hc.first (by simpa using t.first)
  have hd' := NinetyNine.degree_at_slope (by decide : 0 < 3) hc.second (by simpa using t.second)
  norm_num at hw' he hd hd'
  rw [← map_mul MvPolynomial.C] at he
  exact NinetyNine.terminal_nonzero hw' hd hd' he (mul_ne_zero (by norm_num) h.jn)

theorem residue (hw : Piece P Q P R m 30) (hd : m = 2*f.natDegree) :
    entry R 3 (m-1) ≠ 0 := h.residue_of_piece hw rfl hd

end J2.Eightfold.Column
