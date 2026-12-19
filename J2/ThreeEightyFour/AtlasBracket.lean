module

public import J2.ThreeEightyFour.AtlasAxis

/-! # The quadratic and cubic in the inverse coordinate with the original source -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Single21
open MvPolynomial Residue

variable {K : Type*} [Field K] [CharZero K] {P Q : Plane K} {a t b u v w J : K} {h : ℕ}

structure Table (h : ℕ) (P Q : Plane K) (u v b w J : K) : Prop where
  mode : Mode h
  coeff : Coefficients u v b w
  jn : J ≠ 0
  left : Shape h 2 P
  right : Shape h 3 Q
  constant : entry P 0 16 ≠ 0
  bp : entry P 1 0 = w*entry P 2 1
  eq : entry Q 2 0 = w*entry Q 3 1
  source : jac P Q = C J * ray u v b w

omit [CharZero K] in
theorem Input.inner_source (g : Input h P Q a b t J) :
    localJac 64 96 (inner a t P) (inner a t Q) = C J*x K^157 := by
  rw [inner,inner,move,center,localJac_subst_y,localJac_subst_y,g.source]
  simp [shiftY,x,y]

theorem Input.table (g : Input h P Q a b t J) (hc : Coefficients u v b w)
    (hu : a*u = -1) (hv : a*v+t = 0) :
    Table h (out 64 (cubic u v b w) (inner a t P))
      (out 96 (cubic u v b w) (inner a t Q)) u v b w J := by
  have hp := inner_bound g.left.top a t
  have hq := inner_bound g.right.top a t
  have hl := light g.left hc hu hv
  have hr := light g.right hc hu hv
  have ho := offset u v b w
  have hst : Starts (inner a t P) 48 := g.start.shift (Q := shiftY 1 t) (by simp [shiftY,border_x])
  have hn := nonzero (P := inner a t P) g.first g.mode hp hst hl
  have hl' := border_row (P := inner a t P) g.first g.mode hp (by decide) hl
  have hr' := border_row (P := inner a t Q) g.second g.mode hq (by decide) hr
  norm_num only [Nat.reduceMul,Nat.reduceSub] at hl' hr'
  refine ⟨g.mode,hc,g.jn,g.first.shape g.mode (by decide) ho hp hl,
    g.second.shape g.mode (by decide) ho hq hr,hn,hl',hr',?_⟩
  have hs := turn_source hp hq g.inner_source (by decide)
  have hf := Direct.jac_unpad hl hr ho (J := -J) (n := 157) (by
    rw [ho.source,hs,slide,map_mul,map_mul,map_pow,subst_x,subst_C,subst_y]) (by decide)
  rw [jac_swap,map_neg,neg_mul,neg_inj] at hf
  exact hf

theorem Input.reduce (g : Input h P Q a b t J) :
    ∃ U V : Plane K, ∃ u v w, Table h U V u v b w J := by
  obtain ⟨u,v,w,hc,hu,hv⟩ := choose g.an g.bn t
  exact ⟨_,_,_,_,_,g.table hc hu hv⟩

end J2.ThreeEightyFour.Atlas
