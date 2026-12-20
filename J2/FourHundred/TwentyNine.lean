module

public import J2.FourHundred.Table
public import J2.FourHundred.AxisEliminate
public import J2.FourHundred.AxisDescent

/-! # The finite axis forces a common cubic right factor on track 29 -/

@[expose] public section
noncomputable section
namespace J2.FourHundred
open Polynomial Residue Poles

variable {K : Type*} [Field K] {p q : K[X]}
    {P Q H : Plane K} {z : K}

namespace Axis

theorem Fits.compose {D : Params K} (h : Fits D (reflect 9 p))
    (hp : p.natDegree = 9) (hl : D.l = 0) (hr : D.r = 0) :
    p = (X^3+C D.m*X+C D.t).comp (X^3+C D.a*X+C D.b) := by
  have entry (i : ℕ) (hi : i ≤ 9) : (reflect 9 p).coeff i = p.coeff (9-i) := by
    rw [coeff_reflect,revAt_le hi]
  have h0 := (entry 0 (by decide)).symm.trans h.c0
  have h1 := (entry 1 (by decide)).symm.trans h.c1
  have h2 := (entry 2 (by decide)).symm.trans h.c2
  have h3 := (entry 3 (by decide)).symm.trans h.c3
  have h4 := (entry 4 (by decide)).symm.trans h.c4
  have h5 := (entry 5 (by decide)).symm.trans h.c5
  have h6 := (entry 6 (by decide)).symm.trans h.c6
  have h7 := (entry 7 (by decide)).symm.trans h.c7
  have h8 := (entry 8 (by decide)).symm.trans h.c8
  have h9 := (entry 9 (by decide)).symm.trans h.c9
  norm_num [hl,hr] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow,hp]
  norm_num [Finset.sum_range_succ,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,add_comp,mul_comp,pow_comp,map_ofNat]
  ring

theorem Normal.impossible [CharZero K] (h : Normal p q) : False := by
  obtain ⟨s,rev⟩ := h.reverse
  obtain ⟨w,v,f,hs⟩ := rev.series
  obtain ⟨D,t⟩ := hs.fits
  obtain ⟨hl,hr⟩ := hs.flat t
  have he := t.compose h.dp hl hr
  apply h.indecomposable _ _ he
  · rw [add_assoc,natDegree_add_eq_left_of_natDegree_lt,natDegree_X_pow]
    rw [natDegree_X_pow]
    compute_degree
    norm_num
  · rw [add_assoc]
    apply (monic_X_pow 3).add_of_left
    rw [degree_X_pow]
    compute_degree
    norm_num

end Axis

theorem track29 [CharZero K] [IsAlgClosed K] (h : Routed P Q H z 3 5 70 10 70 10 10 1 30 9 7
    ⟨70,10,[]⟩) : False := by
  obtain ⟨U,V,w,J,g⟩ := Axis.input h.toBranch
  obtain ⟨G,p,q,t⟩ := g.weight
  obtain ⟨u,v,a⟩ := t.fiber
  obtain ⟨r,s,k⟩ := a.normal
  exact k.impossible

end J2.FourHundred
