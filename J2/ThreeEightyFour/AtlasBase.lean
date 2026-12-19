module

public import J2.ThreeEightyFour.AtlasValues

/-! # Nonvanishing of the degree-seven constant -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial

variable {K : Type*} [Field K] {A D L f U V H e Z w c g R : K[X]} {p q m n : ℕ} {d t : K}

variable [CharP K p]

private theorem zero_coeffs {m u b y : K} (hp : 40 < p) (n : (257 : K) ≠ 0) (hy : y ≠ 0)
    (a : -216*(b+486) = 0) (c : 648*(b*m-3*b*u-324*m) = 0)
    (f : 81*(8*b*m*u-32*b*u^2+b*y-1296*m^2-432*y) = 0)
    (z : -432*u*(2*b*u^2+81*y) = 0) : False := by
  have nn : ∀ i : ℕ, 0 < i → i ≤ 17 → (i:K) ≠ 0 :=
    fun i h j => Good.natCast_nonzero h (by omega : i < p)
  have n2 : (2:K) ≠ 0 := by simpa using nn 2 (by decide) (by decide)
  have n3 : (3:K) ≠ 0 := by simpa using nn 3 (by decide) (by decide)
  have n5 : (5:K) ≠ 0 := by simpa using nn 5 (by decide) (by decide)
  have n17 : (17:K) ≠ 0 := by simpa using nn 17 (by decide) (by decide)
  have nb : (-216:K) ≠ 0 := by
    convert neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 3 n2) (pow_ne_zero 3 n3)) using 1
    norm_num
  have hb := (mul_eq_zero.mp a).resolve_left nb
  have hb' : b = -486 := by linear_combination hb
  subst b
  have nm : (104976:K) ≠ 0 := by
    convert mul_ne_zero (pow_ne_zero 4 n2) (pow_ne_zero 8 n3) using 1
    norm_num
  have hm : 9*u-5*m = 0 := by
    apply (mul_eq_zero.mp (show 104976*(9*u-5*m) = 0 by linear_combination c)).resolve_left nm
  have nf : (-4374:K) ≠ 0 := by
    convert neg_ne_zero.mpr (mul_ne_zero n2 (pow_ne_zero 7 n3)) using 1
    norm_num
  have hf : 24*m^2+72*m*u-288*u^2+17*y = 0 :=
    (mul_eq_zero.mp (show -4374*(24*m^2+72*m*u-288*u^2+17*y) = 0 by
      linear_combination f)).resolve_left nf
  have h : 425*y-2016*u^2 = 0 := by
    linear_combination 25*hf+(120*m+576*u)*hm
  by_cases nz : u = 0
  · have h' : (5:K)^2*17*y = 0 := by rw [nz] at h; linear_combination h
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 n5) n17) hy h'
  have nu : (-34992:K) ≠ 0 := by
    convert neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 4 n2) (pow_ne_zero 7 n3)) using 1
    norm_num
  have hz : y-12*u^2 = 0 :=
    (mul_eq_zero.mp (show -34992*u*(y-12*u^2) = 0 by linear_combination z)).resolve_left
      (mul_ne_zero nu nz)
  apply mul_ne_zero n hy
  linear_combination h-168*hz

private theorem zero_relation {m u b y : K} (hp : 40 < p) (n : (257:K) ≠ 0) (hy : y ≠ 0)
    (h : let N := 81*(C m+X)*X
         let T := C u+X
         let W := T*(C b*X);
         -16*N^2+8*N*W+C b*X*(81*C y*X)-864*T^2*W-432*T*(81*C y*X) = 0) : False := by
  have hz : C (-216*(b+486))*X^4+C (648*(b*m-3*b*u-324*m))*X^3+
      C (81*(8*b*m*u-32*b*u^2+b*y-1296*m^2-432*y))*X^2+
      C (-432*u*(2*b*u^2+81*y))*X^1 = 0 := by
    simp only [map_mul,map_neg,map_add,map_sub,map_pow,map_ofNat]
    dsimp only at h
    linear_combination h
  apply zero_coeffs (m := m) (u := u) (b := b) hp n hy
  · have hv := congrArg (fun q => coeff q 4) hz
    norm_num only [coeff_add,coeff_C_mul_X_pow,coeff_zero,ite_eq_left,ite_eq_right,zero_add,add_zero] at hv
    exact hv
  · have hv := congrArg (fun q => coeff q 3) hz
    norm_num only [coeff_add,coeff_C_mul_X_pow,coeff_zero,ite_eq_left,ite_eq_right,zero_add,add_zero] at hv
    exact hv
  · have hv := congrArg (fun q => coeff q 2) hz
    norm_num only [coeff_add,coeff_C_mul_X_pow,coeff_zero,ite_eq_left,ite_eq_right,zero_add,add_zero] at hv
    exact hv
  · have hv := congrArg (fun q => coeff q 1) hz
    norm_num only [coeff_add,coeff_C_mul_X_pow,coeff_zero,ite_eq_left,ite_eq_right,zero_add,add_zero] at hv
    exact hv

theorem Ladder.base (h : Ladder 7 U V H e Z w c g R d t)
    (a : Blocks 7 A D L f U V H) (hs : -9*f = w+8*e*V+8*e*Z)
    (hc : c = 108*L+144*e*f+64*e^2*V-8*e*w) (hp : 40 < p) (n : (257:K) ≠ 0) :
    L.eval 0 ≠ 0 := by
  intro hl
  obtain ⟨hz,hw,hc',hr,ht,hd⟩ := h.values a hs hc
  simp [hl] at hz hw hc'
  simp [hl,hw,hz,hc'] at hr ht hd
  subst d t
  have ng := slope_ne h.dg
  have ne := slope_ne h.de
  let s := (g.coeff 1)⁻¹
  let y := g.coeff 1 / e.coeff 1
  let m := y*e.eval 0
  let b := s*c.coeff 1
  have hy : y ≠ 0 := div_ne_zero ng ne
  have hv : 4*(s*R.coeff 1) = 81*y := by
    have hh := h.slope hp
    simp only [mul_zero,sub_zero] at hh
    unfold s y
    field_simp
    linear_combination hh
  have he : C y*dilate s e = C m+X := by
    have ht : y*(s*e.coeff 1) = 1 := by unfold y s; field_simp
    rw [dilate_linear h.de.le,mul_add,← mul_assoc,← map_mul,← map_mul,ht,map_one,one_mul]
  have h4 : 4*dilate s R = 81*C y*X := by
    rw [dilate_linear (show R.natDegree ≤ 1 from h.dr),hr,map_zero,zero_add,← mul_assoc]
    have hh := congrArg (C : K →+* K[X]) hv
    simp only [map_mul C,map_ofNat] at hh
    rw [map_mul,hh]
  have hN : 4*(dilate s e*dilate s R) = 81*(C m+X)*X := by
    rw [← he]
    linear_combination dilate s e*h4
  have hg : dilate s g = C (g.eval 0)+X := by
    rw [dilate_linear h.dg.le,show s*g.coeff 1 = 1 from inv_mul_cancel₀ ng,map_one,one_mul]
  have hb : dilate s c = C b*X := by
    rw [dilate_linear (show c.natDegree ≤ 1 from h.dc.le),hc',map_zero,zero_add]
  have heq := h.equation
  rw [h.hh,h.uu,h.ww] at heq
  have hf := congrArg (dilate s) heq
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero,mul_zero,
    zero_add,add_zero,hg,hb] at hf
  apply zero_relation (m := m) (u := g.eval 0) (b := b) hp n hy
  dsimp only
  rw [← hN,← h4]
  linear_combination 4*hf

end J2.ThreeEightyFour.Atlas
