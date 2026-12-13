module

public import J2.NinetyNine.EightTerminal

/-! # The nonzero coefficient at order three -/

@[expose] public section
noncomputable section
namespace J2.NinetyNine
open Residue

variable {K : Type*} [Field K] {P Q R B V : Plane K} {f : Polynomial K} {J : K} {k : ℕ}

theorem degree_at_slope {b : ℕ} (hb : 0 < b) (hp : Starts P k)
    (hw : Bound (inward 1 b) P (-(k:ℤ))) :
    (border (reindex (inward 1 b) (-(k:ℤ)) 1 P)).natDegree = k := by
  have ht := hp.front_height (by decide : 0 < 1) b
  have hn := ht.nonzero
  have hd := profile_top (homogeneous_face _ _ _)
    (by decide : (1:Fin 2) ≠ 0) (by simp [inward,hb.ne']) hn
  rw [hw.border_reindex]
  norm_num [front] at ht hd
  exact Nat.cast_injective (R := ℤ) (hd.unique ht)

variable [CharZero K]

open Polynomial in
theorem terminal_nonzero (hw : Piece P (x K^24*Q) B (zoom 1 3 V) 16 30)
    (hp : (border P).natDegree = 16) (hq : (border Q).natDegree = 24)
    (hj : localJac 2 3 P Q = MvPolynomial.C J) (hn : J ≠ 0) :
    entry V 3 15 ≠ 0 := by
  intro hr
  obtain ⟨r,c,_,hd,hc,hdiv⟩ := hw.lead (by decide : 24 < 30) hp (by
    intro hh; rw [hh,natDegree_zero] at hp; contradiction)
    (show x K^24*Q-P*0 = x K^24*Q by ring)
  apply Eight.no_short (m := 8) (by decide) (by decide) hp hq hn _ (Eight.small_degree hd hc hr) hdiv
  have he := congrArg border hj
  rw [border_localJac,border_C] at he
  norm_num at he
  linear_combination he

variable [IsAlgClosed K]

theorem Cluster.entry_three (h : Cluster 8 P Q R f J) : entry R 3 17 ≠ 0 := by
  intro hr
  obtain ⟨B,V,hp,hb,hv⟩ := h.focus (by decide) (by decide) (by decide : 3 ≤ 4) hr
  have hc := h.chart (by decide)
  have t := h.eight.1
  have hw := hp.zoom (by decide) hb (by decide : 0 < 1) (by decide : 0 < 3) t.first
    (by decide : 1*(2*8)+30 ≤ 3*30)
  have hq := t.second
  rw [← Nat.cast_mul] at hq
  rw [zoom_eq hq] at hw
  have he := inward_source t.first t.second h.equation
  have hd := degree_at_slope (by decide : 0 < 3) hc.first (by simpa using t.first)
  have hd' := degree_at_slope (by decide : 0 < 3) hc.second (by simpa using t.second)
  norm_num at hw he hd hd'
  rw [← map_mul MvPolynomial.C] at he
  exact terminal_nonzero hw hd hd' he (mul_ne_zero (by norm_num) h.jn) hv

theorem Data.entry_three (h : Data 8 P Q R f J) : entry R 3 17 ≠ 0 := h.cluster.entry_three

end J2.NinetyNine
