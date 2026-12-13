module

public import J2.HundredEight.Slopes
public import J2.NinetyNine.EightEntry

/-! # The coefficient of order four at the sevenfold root -/

@[expose] public section
noncomputable section
namespace J2.Seven
open Residue Double NinetyNine Polynomial

variable {K : Type*} [Field K] {P Q R B V : Plane K} {f : Polynomial K} {J : K}

theorem small_degree {r : Polynomial K} {c : K} (h : r.degree < 14)
    (he : ∀ j, r.coeff j = entry (zoom 1 2 V) 21 j*c) (hr : entry V 4 13 = 0) :
    r.natDegree ≤ 11 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_cases hle : 14 ≤ n
  · exact (degree_lt_iff_coeff_zero r 14).mp h n hle
  rw [he]
  interval_cases n
  · rw [entry_zoom_zero _ (by decide : 0 < 2) (by decide),zero_mul]
  · rw [show (21:ℕ) = 2*4+1*13 from rfl,entry_zoom 1 (by decide : 0 < 2),hr,zero_mul]

variable [CharZero K]

theorem terminal_nonzero (hw : Piece P (x K^21*Q) B (zoom 1 2 V) 14 32)
    (hp : (border P).natDegree = 14) (hq : (border Q).natDegree = 21)
    (hj : localJac 2 3 P Q = MvPolynomial.C J) (hn : J ≠ 0) :
    entry V 4 13 ≠ 0 := by
  intro hr
  obtain ⟨r,c,_,hd,hc,hdiv⟩ := hw.lead (by decide : 21 < 32) hp (by
    intro hh; rw [hh,natDegree_zero] at hp; contradiction)
    (show x K^21*Q-P*0 = x K^21*Q by ring)
  apply Eight.no_short (m := 7) (by decide) (by decide) hp hq hn _ (small_degree hd hc hr) hdiv
  have he := congrArg border hj
  rw [border_localJac,border_C] at he
  norm_num at he
  linear_combination he

variable [IsAlgClosed K]

theorem no_vanish_chart (hc : Chart P Q 2 3 4 3 7) (hw : Vanishes P Q 14 32 4) : False := by
  obtain ⟨B,V,hp,hb,hv⟩ := hw
  obtain ⟨J,hn,hj⟩ := hc.equation
  have t := HundredEight.seven_chart hc
  have hw := hp.zoom (by decide) hb (by decide : 0 < 1) (by decide : 0 < 2) t.first
    (by decide : 1*(2*7)+32 ≤ 2*32)
  have hq := t.second
  rw [← Nat.cast_mul] at hq
  rw [zoom_eq hq] at hw
  have he := inward_source t.first t.second hj
  have hd := degree_at_slope (by decide : 0 < 2) hc.first (by simpa using t.first)
  have hd' := degree_at_slope (by decide : 0 < 2) hc.second (by simpa using t.second)
  norm_num at hw he hd hd'
  rw [← map_mul MvPolynomial.C] at he
  exact terminal_nonzero hw hd hd' he (mul_ne_zero (by norm_num) hn) hv

theorem no_vanish (h : Column 4 3 8 7 P Q f J) (hw : Vanishes P Q 14 32 4) : False :=
  no_vanish_chart (h.chart (by decide)) hw

theorem entry_four (h : Strip 4 3 8 7 5 P Q R f J) : entry R 4 15 ≠ 0 := by
  intro hr
  obtain ⟨B,V,hp,hb,hv⟩ := h.focus (i := 4) (by decide) (by decide) (by decide) (by decide)
    (by decide : 4+2*(2*4) < 32) hr (by intro j hj h'; omega)
  exact no_vanish h.toColumn ⟨B,V,hp,hb,hv⟩

end J2.Seven
