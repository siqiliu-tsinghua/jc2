module

public import J2.OneThirtyTwo.TwoOrbits

/-! # Exclusion of the sixfold branch in degree (99,132) -/

@[expose] public section
noncomputable section
namespace J2.OneThirtyTwo
open Residue MvPolynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H R : Plane K} {J z : K} {f : Polynomial K}

theorem no_six (h : Chart P Q 3 4 3 2 6)
    (hv : Vanishes Q (P^2) 24 80 7) : False := by
  obtain ⟨t,c,H,hH,hs⟩ := six h
  obtain ⟨S,hS,_⟩ := h.clock t c hH
  obtain ⟨u,v,D,hu,hw,hd,huv,he,hf⟩ := two_orbits hS (hH.degree t.bp) hs (by
    intro i h₀ h₃ h₆
    by_contra hn
    have hm := hH.column_class t.coprime hn
    have hl := Polynomial.le_natDegree_of_ne_zero hn
    rw [hH.degree t.bp] at hl
    unfold Nat.ModEq at hm
    omega)
  rw [hf] at hs
  have hcop := hs.of_mul_right.isCoprime
  obtain ⟨α,β,hα,hβ,hp,hq⟩ := hH.powers
  obtain ⟨B,W,hB,hb,hr⟩ := hv
  have hW := hB.zoom (by decide) hb t.ap t.bp t.second (by decide : 1*24+128 ≤ 3*80)
  have hF := t.first
  rw [← Nat.cast_mul] at hF
  rw [map_pow,zoom_eq hF,mul_pow,← pow_mul] at hW
  obtain ⟨J,hn,hJ⟩ := h.equation
  have hj := inward_source t.first t.second hJ
  norm_num at hW hj
  rw [← map_mul C] at hj
  refine no_pair hu hw huv he hcop (mul_ne_zero hα (pow_ne_zero 3 hd))
    (mul_ne_zero hβ (pow_ne_zero 4 hd)) (mul_ne_zero (by norm_num) hn) ?_ ?_ hj hW ?_
  · have ht := t.first.border_reindex 1
    rw [show face _ _ _ = _ from hp,map_mul,map_pow,col_C,hf,mul_pow] at ht
    norm_num at ht
    rw [ht,map_mul,map_pow,mul_assoc]
  · have ht := t.second.border_reindex 1
    rw [show face _ _ _ = _ from hq,map_mul,map_pow,col_C,hf,mul_pow] at ht
    norm_num at ht
    rw [ht,map_mul,map_pow,mul_assoc]
  · exact (entry_zoom 1 (by decide : 0 < 3) W 7 23).trans hr

theorem exclude_six (h : Branch P Q H z 33 3 4 24 9 3 1 3 2 6) : False := by
  obtain ⟨_,_,_,_,_,w,ht,_⟩ := Poles.input h (γ := 4) rfl (by decide)
  exact no_six (w.chart ht (by decide)) (focus w ht)

end J2.OneThirtyTwo
