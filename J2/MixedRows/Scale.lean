module

public import J2.MixedRows.Read
public import J2.FoldPlane.Dilation

/-! # Three compatible scalings of the mixed equations -/

@[expose] public section
noncomputable section
namespace J2.MixedRows
open Polynomial Residue Fold FoldPlane Sixteen

variable {K : Type*} [Field K] {T U : Board K} {f : K[X]} {b t u z : K}
    {r k m n : ℕ}

def factor (z u : K) (r : ℕ) : K :=
  if r = 0 then z^20*u^17
  else if r ≤ 7 then z^r
  else if r = 8 then z^8
  else if r = 9 then z^12
  else z^4/u^11

def stretch (z u t : K) (T : Board K) : Board K :=
  fun r => scale (factor z u r) u t (T r)

theorem Rows.stretch (h : Rows T) (z t : K) (hu : u ≠ 0) :
    Rows (MixedRows.stretch z u t T) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro r k m hm ht
    exact h.sparse r k m hm (by intro he; simp [MixedRows.stretch,scale,he] at ht)
  · intro k m
    unfold MixedRows.stretch
    rw [scaled,h.fg k m]
    split
    · rename_i hj
      obtain ⟨rfl,rfl⟩ := hj
      norm_num [scale,factor]; ring
    rw [zero_mul]
  · intro k m hm
    unfold MixedRows.stretch
    rw [scaled,h.fd k m hm]
    split
    · rename_i hk
      have he : u^k = u^(k-11)*u^11 := by rw [← pow_add,Nat.sub_add_cancel hk]
      norm_num [scale,factor]
      rw [he]
      field_simp
    rw [zero_mul]
  · intro k m hm
    unfold MixedRows.stretch FiveTable.square
    rw [scaled,h.gd k m hm]
    split
    · rename_i hk
      have he : u^k = u^(k-11)*u^11 := by rw [← pow_add,Nat.sub_add_cancel hk]
      rw [scaled,he,FiveTable.square]
      norm_num [factor]
      field_simp
    rw [zero_mul]
  · have hh (F : Series K) (c : K) : FiveTable.square (scale c u t F) =
        scale (c*c) u t (FiveTable.square F) := by
      funext k m
      rw [FiveTable.square,scaled,scale,FiveTable.square]
      ring
    unfold MixedRows.stretch cube
    rw [hh,hh,scaled,show Fold.row (FiveTable.square (T 8)) (T 8) (coeffs (fun _ _ _ _ => 1)) 12 12 = _ from h.top.symm]
    norm_num [scale,factor]; ring
  intro r hr hr' k m ht
  unfold MixedRows.stretch
  rw [scaled,h.moments r hr hr' k m ht,zero_mul]

def adjust (z u : K) (f : K[X]) := C (z^4)*f.comp (C u*X)

theorem Sheet.stretch (h : Sheet T f b) (hz : z ≠ 0) (hu : u ≠ 0) (ht : t ≠ 0) :
    Sheet (MixedRows.stretch z u t T) (adjust z u f) (z*b) := by
  refine ⟨h.toRows.stretch z t hu,mul_ne_zero hz h.bn,?_,?_,?_,?_,?_,?_⟩
  · simp [MixedRows.stretch,scale,factor,h.jn,hz,hu,ht]
  · rw [adjust,coeff_C_mul,comp_C_mul_X_coeff,h.base,mul_pow,pow_zero,mul_one]
  · intro k
    rw [adjust,mul_pow,← pow_comp,← map_pow,coeff_C_mul,comp_C_mul_X_coeff]
    norm_num [MixedRows.stretch,scale,factor,h.first]; ring
  · intro k
    rw [adjust,mul_pow,← pow_comp,← map_pow,coeff_C_mul,comp_C_mul_X_coeff]
    norm_num [MixedRows.stretch,scale,factor,h.second]; ring
  · intro r hr hr'
    simp [MixedRows.stretch,scale,factor,h.low r hr hr',hr.ne',hr',mul_pow,mul_comm]
  obtain ⟨P,Q,hp,hq⟩ := h.realize
  exact ⟨J2.dilate t u (factor z u 8) P,J2.dilate t u (factor z u 9) Q,
    by rw [tab_dilate,hp]; rfl,by rw [tab_dilate,hq]; rfl⟩

end J2.MixedRows
