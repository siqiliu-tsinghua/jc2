module

public import J2.ThreeNinetyOne.Eleven.Moments

/-! # The one-variable system at the inverted edge -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q R A B : Plane K} {J β δ z u v : K} {i j n m : ℕ}
    {f g a b p q t s : K[X]}

structure System (f g a b p q t s : K[X]) (β z J : K) : Prop where
  nz : β ≠ 0
  jn : J ≠ 0
  fe : f.eval 0 = β^4
  ge : g.eval 0 = β^5
  ae : a.eval 0 = 4*β^3
  df : f.natDegree ≤ 22
  dg : g.natDegree ≤ 27
  da : a.natDegree ≤ 23
  db : b.natDegree ≤ 28
  dp : p.natDegree ≤ 24
  dq : q.natDegree ≤ 29
  dt : t.natDegree ≤ 25
  ds : s.natDegree ≤ 30
  atop : a.coeff 23 = 0
  ptop : p.coeff 24 = -2*z*f.coeff 22
  ttop : t.coeff 25 = 0
  top : GD.theta 5 4 f g = C (-J)*X^49
  first : pair 3 5 a g + pair 4 4 f b = 0
  second : pair 2 5 p g + pair 3 4 a b + pair 4 3 f q = C (-4*J*z)*X^51
  third_row : pair 1 5 t g + pair 2 4 p b + pair 3 3 a q + pair 4 2 f s = 0
  even : X^12 ∣ variance f a p
  odd : X^18 ∣ third f a p t

theorem Model4.system (h : Model4 A B β z J) :
    System (slice A 4) (slice B 5) (slice A 3) (slice B 4)
      (slice A 2) (slice B 3) (slice A 1) (slice B 2) β z J := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h.layers
  obtain ⟨u,hu,_⟩ := h.light
  rw [quartic_eq h.axes.1] at hu
  obtain ⟨he,ho,_⟩ := centered hu
  obtain ⟨df,dg⟩ := h.sizes (i:=0) (by decide)
  obtain ⟨da,db⟩ := h.sizes (i:=1) (by decide)
  obtain ⟨dp,dq⟩ := h.sizes (i:=2) (by decide)
  obtain ⟨dt,ds⟩ := h.sizes (i:=3) (by decide)
  obtain ⟨ha,hp,ht⟩ := h.leading
  refine ⟨h.nz,h.jn,?_,?_,?_,df,dg,da,db,dp,dq,dt,ds,ha,hp,ht,h₀,h₁,h₂,h₃,he,ho⟩
  · rw [slice_border,h.first]
    norm_num [pow_succ,add_mul,mul_add,mul_assoc,coeff_mul_X,coeff_one,coeff_X,coeff_add]
  · rw [slice_border,h.second]
    norm_num [pow_succ,add_mul,mul_add,mul_assoc,coeff_mul_X,coeff_one,coeff_X,coeff_add]
  · rw [slice_border,h.first]
    norm_num [pow_succ,add_mul,mul_add,mul_assoc,coeff_mul_X,coeff_one,coeff_X,coeff_add]
    ring

end J2.ThreeNinetyOne.Eleven
