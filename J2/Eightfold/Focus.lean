module

public import J2.Eightfold.Input

/-! # Weighted moments up to order five see only the eightfold root -/

@[expose] public section
noncomputable section
namespace J2.Eightfold.Data
open Residue

variable {K : Type*} [Field K] {P Q R B W L : Plane K} {m i : ℕ}
  {f : Polynomial K} {J : K}

open Polynomial in
theorem mother (h : Data P Q R f J) :
    ∃ M : Polynomial K, M.Monic ∧ M.natDegree = 4 ∧ M.eval 0 ≠ 0 ∧ f = X^8*M := by
  obtain ⟨g,hg,hgn⟩ := order_factor h.monic.ne_zero 0
  rw [h.root,map_zero,sub_zero] at hg
  have gm := h.monic
  rw [hg] at gm
  have hg' := (monic_X_pow 8).of_mul_monic_left gm
  have hd := h.deg
  rw [hg,natDegree_mul (pow_ne_zero _ X_ne_zero) hg'.ne_zero,natDegree_X_pow] at hd
  exact ⟨g,hg',by omega,hgn,hg⟩

variable [CharZero K] [IsAlgClosed K]

theorem light (h : Data P Q R f J) (hw : Piece P (L*Q) B W m 30)
    (hm : 0 < m) (hle : m ≤ 8) (hi : i ≤ 5) : entry W i (m-1) = 0 := by
  by_contra hn
  obtain ⟨z,l,U,V,hl,hl',hz,hv,hu,he⟩ := hw.pole hm (by omega : i < 30) hn
  have hh := h.small (hz.trans_le (hl'.trans hle))
  rw [hz] at hh
  have ht := hv.power_weight hl hu (show i+2*6 < 30 by omega) he
    ((h.source.multiple L).centered z) (by omega)
  interval_cases l <;> omega

open Polynomial in
theorem focus (h : Data P Q R f J) (hw : Piece P (L*Q) P W 24 30)
    (hi : i ≤ 5) (hr : entry W i 23 = 0) :
    ∃ U V : Plane K, Piece P (L*Q) U V 16 30 ∧ border U = X^16 ∧ entry V i 15 = 0 := by
  obtain ⟨g,hg,hd,hgn,he⟩ := h.mother
  have hf : border P = X^16*g^2 := by rw [h.first,he,mul_pow,← pow_mul]
  have hc : IsCoprime (X^16) (g^2) := by
    have hc := coprime_linear hgn
    rw [map_zero,sub_zero] at hc
    exact hc.pow_left.pow_right
  obtain ⟨B₁,B₂,R₁,R₂,h₁,h₂,e₁,_,hs⟩ := hw.split (k := 16) (l := 8) (by decide) (by decide)
    (monic_X_pow _) (natDegree_X_pow _) (hg.pow 2) (by rw [natDegree_pow,hd]) hf hc
    (by omega : i < 30)
  rw [h.light h₂ (by decide) le_rfl hi,add_zero] at hs
  exact ⟨B₁,R₁,h₁,e₁,hs.symm.trans hr⟩

theorem entry_three (h : Data P Q R f J) : entry R 3 23 ≠ 0 := by
  intro hr
  obtain ⟨B,V,hp,hb,hv⟩ := h.focus (L := 1) (by rw [one_mul]; exact h.table.forward 30)
    (by decide : 3 ≤ 5) hr
  rw [one_mul] at hp
  have hc := h.chart
  have t := h.eight.1
  have hw := hp.zoom (by decide) hb (by decide : 0 < 1) (by decide : 0 < 3) t.first
    (by decide : 1*(2*8)+30 ≤ 3*30)
  have hq := t.second
  rw [← Nat.cast_mul] at hq
  rw [zoom_eq hq] at hw
  have he := inward_source t.first t.second h.equation
  have hd := NinetyNine.degree_at_slope (by decide : 0 < 3) hc.first (by simpa using t.first)
  have hd' := NinetyNine.degree_at_slope (by decide : 0 < 3) hc.second (by simpa using t.second)
  norm_num at hw he hd hd'
  rw [← map_mul MvPolynomial.C] at he
  exact NinetyNine.terminal_nonzero hw hd hd' he (mul_ne_zero (by norm_num) h.jn) hv

end J2.Eightfold.Data
