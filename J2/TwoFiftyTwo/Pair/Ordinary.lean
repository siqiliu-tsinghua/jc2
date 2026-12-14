module

public import J2.TwoFiftyTwo.Width
public import J2.TwoThirtyOne.End

/-! # Noncancellation of the ordinary residue at order fifteen -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo
open Polynomial Poles Residue TwoThirtyOne

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q Z R : Plane K} {f u : Polynomial K} {J z ε : K}
    {W : Plane K} {g : Polynomial K} {v : K} {i : ℕ}

theorem ordinary_value (h : Quartics P Q f J) (ho : f.rootMultiplicity z = 4)
    (hf : f = (X-C z)^4*g) (hv : Value (center z P) (center z Q) 8 200 15 v) :
    50*J^3+343*(g.eval z)^2*v^5 = 0 := by
  have hc := h.chart ho (by decide)
  obtain ⟨A,B,T,form,hd,he,hdiv⟩ := hc.contribution
    h.first h.second (h.centered z) (a := 5) (b := 7) (d := 1)
    (by decide +kernel) (by decide) rfl rfl (by decide) rfl (by decide) hf hv
  exact ordinary_law (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using form) h.jn hd he hdiv

theorem ordinary_nonzero (h : Quartics P Q f J) (hw : Piece P Q R W 18 200)
    (hb : border R = border P) : entry W 15 17 ≠ 0 := by
  intro he
  have hf := hb.trans h.first
  obtain ⟨g,U,V,w,hg,hd,_,h₁,hs,hU,hv,h₂⟩ :=
    hw.at_root (r := 2) (m := 9) hf h.monic h.degree h.rightRoot
      (by decide) (by decide) (by decide) (by decide : 15 < 200)
  have hr := h.leftRoot
  rw [h₁,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hg.ne_zero),
    rootMultiplicity_eq_zero (p := (X-C 1)^4) (by simp [IsRoot]),zero_add] at hr
  have ho : (border U).rootMultiplicity 0 = 8 := by rw [hU,order_pow hg.ne_zero,hr]
  have h₀ := hs.select ho (by decide) (by decide) (i := 15) (by decide) h.source (by
    intro t ht _
    have hl := other_order hg.ne_zero hr ht
    rw [hU,order_pow hg.ne_zero]
    norm_num
    omega)
  change entry W 15 17 = w + entry V 15 9 at h₂
  have hn : w = -entry V 15 9 := eq_neg_of_add_eq_zero_left (h₂.symm.trans he)
  rw [hn] at hv
  obtain ⟨M,hm⟩ := h.factor
  have hl := ordinary_value h h.leftRoot (g := (X-1)^4*M)
    (by rw [hm.factor,TwoTwentyEight.span,mul_pow,map_zero,sub_zero,mul_assoc]) h₀
  have ht := ordinary_value h h.rightRoot (g := X^4*M)
    (by rw [hm.factor,TwoTwentyEight.span,mul_pow,map_one,mul_comm (X^4),mul_assoc]) hv
  norm_num at hl ht
  have hx : entry V 15 9 ≠ 0 := by
    intro hx
    rw [hx] at hl
    simp [h.jn] at hl
  apply hm.distinct_square h
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (343:K) ≠ 0) (pow_ne_zero 5 hx))
  linear_combination hl-ht

theorem ordinary_early (h : Face 2 7 3 2 9 P Q f J) (hw : Piece P Q R W 18 200)
    (hs : ∀ t, f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 4)
    (hi : i < 15) : entry W i 17 = 0 := by
  by_contra hn
  obtain ⟨t,k,U,V,hk,_,_,ha,hv,hU,hV⟩ :=
    hw.local_pole (by decide) (by omega : i < 200) hn
  rw [h.first,order_pow h.monic.ne_zero] at ha
  rcases hs t with ht|ht
  · rw [show k = 2 by omega] at hv hU hV
    have hl := hv.weight (by decide) hU (by omega) hV (h.source.centered t) (by decide)
    omega
  rw [ht] at ha
  rw [← ha] at hv hU hV
  exact hV ((initial_four h ht hi.le ⟨U,V,hv,hU,rfl⟩).mpr hi)

variable {w : K}

omit [CharZero K] [IsAlgClosed K] in
theorem normalize (h : Face 2 7 3 2 9 P Q f J) (hz : f.rootMultiplicity z = 4)
    (hw : f.rootMultiplicity w = 4) (hne : w ≠ z) :
    ∃ g j, Quartics (dilate 1 (w-z) ((w-z)^18)⁻¹ (center z P))
      (dilate 1 (w-z) ((w-z)^63)⁻¹ (center z Q)) g j := by
  have ht := h.translate z
  have hb := sub_ne_zero.mpr hne
  obtain ⟨j,hj⟩ := ht.rescale hb
  refine ⟨_,_,hj,?_,?_⟩
  · rw [scaled_order_at hb ht.monic.ne_zero,order_comp h.monic.ne_zero
      (by rw [derivative_add,derivative_C]; simp),eval_add,eval_X,eval_C,mul_zero,zero_add,hz]
  rw [scaled_order_at hb ht.monic.ne_zero,order_comp h.monic.ne_zero
    (by rw [derivative_add,derivative_C]; simp),eval_add,eval_X,eval_C,mul_one,sub_add_cancel,hw]

theorem ordinary_direct (h : Face 2 7 3 2 9 P Q f J) (hz : f.rootMultiplicity z = 4)
    (hw : f.rootMultiplicity w = 4) (hne : w ≠ z)
    (hs : Piece P Q R W 18 200) (hb : border R = border P) :
    entry W 15 17 ≠ 0 := by
  obtain ⟨g,j,hq⟩ := normalize h hz hw hne
  have hn := sub_ne_zero.mpr hne
  have ht := (hs.shift z).scale 1 hn (inv_ne_zero (pow_ne_zero 18 hn)) ((w-z)^63)⁻¹
  intro he
  apply ordinary_nonzero hq ht
  · rw [border_dilate,border_dilate,border_center,border_center,hb]
  rw [entry_dilate,shift_entry hs.low (by decide),he,mul_zero]

end J2.TwoFiftyTwo
