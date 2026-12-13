module

public import J2.Eightfold.Residue
public import J2.Trace.Piece
public import J2.Residue.Unpad

/-! # The first terms of the residue at an eightfold center -/

@[expose] public section
noncomputable section
namespace J2.Eightfold.Column
open Residue Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q B R : Plane K}
  {m i : ℕ} {f : Polynomial K} {J : K}
  (h : Column P Q f J)
include h

theorem below_three (hw : Piece P Q B R m 30) (hm : 0 < m)
    (hi : i < 3) : entry R i (m-1) = 0 := by
  by_contra hn
  obtain ⟨z,k,U,V,hk,_,hz,hv,hu,he⟩ := hw.pole hm (by omega : i < 30) hn
  rw [h.first,order_pow h.monic.ne_zero] at hz
  by_cases hne : z = 0
  · subst z
    rw [h.root] at hz
    subst k
    simp only [center,map_zero,add_zero,subst_id] at hv
    have t := tie h.chart
    have hh := hv.zoom (by decide) hu (by decide : 0 < 1) (by decide : 0 < 3)
      t.first (by decide : 1*(2*8)+30 ≤ 3*30)
    have hq := t.second
    rw [← Nat.cast_mul] at hq
    rw [zoom_eq hq] at hh
    obtain ⟨S,_,hs⟩ := Piece.unpad (n := 24) (N := 6) hh
    apply he
    rw [← entry_zoom 1 (by decide : 0 < 3),hs,entry_x_pow_mul (by omega)]
  have := h.simple z hne
  have ht := hv.weight hk hu (by omega : i+2*6 < 30) he (h.source.centered z) (by omega)
  norm_num at ht
  have := mul_nonpos_of_nonpos_of_nonneg (show (6:ℤ)+i-9 ≤ 0 by omega) (Int.natCast_nonneg k)
  omega

end J2.Eightfold.Column
