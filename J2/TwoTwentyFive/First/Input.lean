module

public import J2.Fold.Rows
public import J2.Path.SingleOrbit
public import J2.Cover.Full
public import J2.Poles.Translate
public import J2.OneSeventyFive.Doubles
public import J2.Sixfold.Shift
public import J2.Cover.Orbit

/-! # The full column at (125,225) after the forced linear shift -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFive.Full
open Fold Residue Polynomial

variable {K : Type*} [Field K] {P Q R : Plane K} {J z : K} {n m k : ℕ}

structure Frame (P Q : Plane K) (z J : K) : Prop where
  zn : z ≠ 0
  jn : J ≠ 0
  p : border P = X^20*(X+C z)^5
  q : border Q = X^36*(X+C z)^9
  left : Level (dir 1 1) P 25
  right : Level (dir 1 1) Q 45
  low : Lower 20 P
  high : Lower 36 Q
  source : localJac 25 45 P Q = MvPolynomial.C J*x K^66

variable [CharZero K] [IsAlgClosed K]

theorem input (h : Branch P Q R z 25 5 9 20 5 5 1 5 4 4) :
    ∃ U V : Plane K, ∃ t J : K, Frame U V t J := by
  obtain ⟨_,_,_,_,g,_,_⟩ := Cover.full h (γ := 6) rfl rfl
  obtain ⟨hz,_⟩ := h.single_orbit (l := 1) (by decide) (by decide +kernel)
  have hh := Cover.positive_zero h
  have h₀ : (GD.unitLeading (col R)).rootMultiplicity 0 = 1 := by omega
  obtain ⟨A,B,_,g'⟩ := g.unit (by decide) (by decide) hh.1 (by omega)
    (OneSeventyFive.step g.coprime (by decide))
  have hn := pow_ne_zero 5 h.root_ne
  obtain ⟨U,V,path,_,t⟩ := (g'.chart hz (by decide)).forced (a := 6) (b := 5)
    (by decide +kernel) (by decide) rfl
  obtain ⟨a,rfl,rfl⟩ := Sixfold.linear path t (by decide)
  have hu := (g'.translate (z^5)).shear (by decide : 0 < 1) le_rfl a
  have hf : (GD.unitLeading (col R)).comp (X+C (z^5)) = X^4*(X+C (z^5)) := by
    rw [two_roots g'.monic hn g'.degree h₀ hz,pow_one,mul_comp,X_comp,
      pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,mul_comm]
  refine ⟨_,_,_,_,hn,hu.jn,?_,?_,hu.table.first,hu.table.second,t.first,t.second,hu.equation⟩
  · rw [hu.first,hf,mul_pow,← pow_mul]
  · rw [hu.second,hf,mul_pow,← pow_mul]

end J2.TwoTwentyFive.Full
