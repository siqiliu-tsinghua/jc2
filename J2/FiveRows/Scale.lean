module

public import J2.FiveRows.Read

/-! # Three independent changes of scale including the inhomogeneous sources -/

@[expose] public section
noncomputable section
namespace J2.FiveRows
open Polynomial Residue Fold FoldPlane

variable {K : Type*} [Field K] {T U : Board K} {f : K[X]} {b t u z : K}
    {r k m n : ℕ}

def factor (z u : K) (r : ℕ) : K :=
  if r = 0 then z^20*u^17
  else if r ≤ 4 then z^r
  else if r = 5 then z^4
  else if r = 6 then z^8
  else if r = 7 then z^12
  else z^4/u^11

def stretch (z u t : K) (T : Board K) : Board K :=
  fun r => scale (factor z u r) u t (T r)

theorem Rows.stretch (h : Rows T) (z t : K) (hu : u ≠ 0) :
    Rows (FiveRows.stretch z u t T) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro r k m hm ht
    exact h.sparse r k m hm (by intro he; simp [FiveRows.stretch,scale,he] at ht)
  · intro k m hm
    unfold FiveRows.stretch
    rw [scaled,h.fg k m hm]
    split
    · rename_i hj
      obtain ⟨rfl,rfl⟩ := hj
      norm_num [scale,factor]; ring
    rw [zero_mul]
  · intro k m hm
    unfold FiveRows.stretch
    rw [scaled,h.fd k m hm]
    split
    · rename_i hk
      have he : u^k = u^(k-11)*u^11 := by rw [← pow_add,Nat.sub_add_cancel hk]
      norm_num [scale,factor]
      rw [he]
      field_simp
    rw [zero_mul]
  · intro k m hm
    unfold FiveRows.stretch FiveTable.square
    rw [scaled,h.gd k m hm]
    split
    · rename_i hk
      have he : u^k = u^(k-11)*u^11 := by rw [← pow_add,Nat.sub_add_cancel hk]
      rw [scaled,he,FiveTable.square]
      norm_num [factor]
      field_simp
    rw [zero_mul]
  · intro k m hm
    unfold FiveRows.stretch FiveTable.square
    rw [scaled,show Fold.row (T 5) (T 5) (coeffs (fun _ _ _ _ => 1)) k m = _ from h.sq k m hm]
    norm_num [scale,factor]; ring
  intro r hr hr' k m hk hm ht
  unfold FiveRows.stretch
  rw [scaled,h.moments r hr hr' k m hk hm ht,zero_mul]

def adjust (z u : K) (f : K[X]) := C (z^4)*f.comp (C u*X)

theorem Realizes.stretch (h : Realizes T f) (hz : z ≠ 0) (hu : u ≠ 0) (ht : t ≠ 0) :
    Realizes (FiveRows.stretch z u t T) (adjust z u f) := by
  obtain ⟨P,W,hc,hp,hw⟩ := h
  have hh := hc.dilate ht hu (pow_ne_zero 4 hz)
    (by simp [hz,hu] : 1/(z^4*u^11) ≠ 0)
  rw [← pow_mul,show 4*2 = 8 by decide,show z^8*(1/(z^4*u^11)) = z^4/u^11 by
    field_simp] at hh
  refine ⟨_,_,hh,?_,?_⟩
  · intro k m hm; rw [tab_dilate]; simp [FiveRows.stretch,factor,scale,hp k m hm]
  intro k m hm; rw [tab_dilate]; simp [FiveRows.stretch,factor,scale,hw k m hm]

theorem Sheet.stretch (h : Sheet T f b) (hz : z ≠ 0) (hu : u ≠ 0) (ht : t ≠ 0) :
    Sheet (FiveRows.stretch z u t T) (adjust z u f) (z*b) := by
  refine ⟨h.toRows.stretch z t hu,mul_ne_zero hz h.bn,?_,?_,?_,?_,?_,?_,
    h.contact.stretch hz hu ht⟩
  · simp [FiveRows.stretch,scale,factor,h.jn,hz,hu,ht]
  · rw [adjust,coeff_C_mul,comp_C_mul_X_coeff,h.base,mul_pow,pow_zero,mul_one]
  · intro k; rw [adjust,coeff_C_mul,comp_C_mul_X_coeff]
    simp [FiveRows.stretch,scale,factor,h.root]; ring
  · intro k
    rw [adjust,mul_pow,← pow_comp,← map_pow,coeff_C_mul,comp_C_mul_X_coeff]
    norm_num [FiveRows.stretch,scale,factor,h.first]; ring
  · intro k
    rw [adjust,mul_pow,← pow_comp,← map_pow,coeff_C_mul,comp_C_mul_X_coeff]
    norm_num [FiveRows.stretch,scale,factor,h.second]; ring
  intro r hr hr'
  simp [FiveRows.stretch,scale,factor,h.low r hr hr',hr.ne',hr',mul_pow,mul_comm]

end J2.FiveRows
