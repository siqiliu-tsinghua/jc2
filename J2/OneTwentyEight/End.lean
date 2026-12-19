module

public import J2.OneTwentyEight.Terminal

/-! # Contradiction at either of the two conjugate triple roots -/

@[expose] public section
noncomputable section
namespace J2.OneTwentyEight
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H R : Plane K}
  {z J : K} {f : Polynomial K}

theorem nonzero (h : Chart P Q 3 4 8 3 6) (v : Value P Q 18 64 10 0) : False := by
  obtain ⟨F,G,path,hc,t,w,hw,hh⟩ := child h
  have hv := v.shifts (by decide) path
  have ho := hh.first.ord
  rw [centerFace,border_subst,map_add,border_y,border_C,← rootMultiplicity_eq_natTrailingDegree] at ho
  obtain ⟨U,V,hp,hb,hr⟩ := hv
  have hu := hp.zoom (by decide) hb t.ap t.bp t.first (by decide : 1*18+96 ≤ 2*64)
  have hd := hc.first.column_degree t.ap t.bp t.first
  have h₁ : entry (zoom 1 2 V) 37 (9+9-1) = 0 :=
    (entry_zoom 1 (by decide : 0 < 2) V 10 17).trans hr
  obtain ⟨Y,W,hW,hY,hw'⟩ := hu.mirror_split (by decide : 0 < 9) hd
    (mirror_half (m := 18) t.first (by decide)) (mirror_zoom G) hw ho
    (by decide) (by decide : 37 < 96) (by decide) h₁
  have hq := t.second
  rw [← Nat.cast_mul] at hq
  rw [zoom_eq hq] at hW
  have hV := hW.shift w
  have hY' : border (center w Y) = X^9 := by
    rw [border_center,hY,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right]
  have hZ := (shift_entry hW.low (by decide) w 37).trans hw'
  rw [center,map_mul,map_pow,subst_x] at hV
  obtain ⟨U',V',path',h',t'⟩ := hh.forced (a := 13) (b := 4)
    (by decide +kernel) (by decide) (by decide)
  apply terminal h' t'
  refine Vanishes.padded ?_ (by decide) path'
  norm_num at hV ⊢
  exact ⟨_,_,hV,hY',hZ⟩

theorem impossible (h : Input P Q R f J) (hz : f.rootMultiplicity z = 6) : False :=
  nonzero (h.chart hz (by decide)) (focus h hz)

theorem exclude (h : Branch P Q H z 32 3 4 24 8 4 1 8 3 6) : False := by
  obtain ⟨_,_,_,_,_,w,ht,_⟩ := input h (γ := 5) rfl (by decide)
  exact impossible w ht

end J2.OneTwentyEight
