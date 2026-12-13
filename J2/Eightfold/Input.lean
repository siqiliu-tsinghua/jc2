module

public import J2.Poles.Forced
public import J2.NinetyNine.EightEntry

/-! # The normalized column with one eightfold root and four simple roots -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Residue

variable {K : Type*} [Field K] {P Q R H : Plane K} {f : Polynomial K} {J z : K}

structure Data (P Q R : Plane K) (f : Polynomial K) (J : K) : Prop where
  table : Table P Q R 24 36 4
  monic : f.Monic
  deg : f.natDegree = 12
  root : f.rootMultiplicity 0 = 8
  first : border P = f^2
  second : border Q = f^3
  jn : J ≠ 0
  equation : localJac 6 9 P Q = MvPolynomial.C J*x K^13

theorem Data.source (h : Data P Q R f J) : Source P Q 6 9 2 :=
  ⟨J,by norm_num; exact h.equation⟩

theorem Data.reverse (h : Data P Q R f J) :
    Source (invert 4 24 P) (invert 4 36 Q) 90 135 2 :=
  h.table.source h.source (by decide) (by decide) (by decide)

open MvPolynomial in
theorem input [CharZero K] (h : Branch P Q H z 45 2 3 33 12 3 1 3 2 8) :
    ∃ U V W : Plane K, ∃ g : Polynomial K, ∃ j : K, Data U V W g j := by
  obtain ⟨U,V,W,g,j,u,hr,_⟩ := Poles.input h (γ := 4) rfl rfl
  let a := z^3
  have hp : Bound (dir 1 4) (center a U) (24*4) :=
    u.table.first.subst (bound_x _ _) (bound_center (by decide) a)
  have hq : Bound (dir 1 4) (center a V) (36*4) :=
    u.table.second.subst (bound_x _ _) (bound_center (by decide) a)
  have hm : MonicY (center a U) 24 :=
    ⟨shift_bound u.table.monic.bound _,(shift_slice u.table.monic.bound _).trans u.table.monic.top⟩
  obtain ⟨S,hs⟩ := table hm (by decide) (by decide : 0 < 4) hp (n := 36) hq
  refine ⟨_,_,S,g.comp (Polynomial.X+Polynomial.C a),j,hs,
    u.monic.comp (Polynomial.monic_X_add_C _) (by simp),?_,?_,?_,?_,u.jn,?_⟩
  · rw [Polynomial.natDegree_comp,Polynomial.natDegree_X_add_C,mul_one,u.degree]
  · rw [order_comp u.monic.ne_zero (by simp),Polynomial.eval_add,Polynomial.eval_X,
      Polynomial.eval_C,zero_add]
    exact hr
  · rw [border_center,u.first,Polynomial.pow_comp]
  · rw [border_center,u.second,Polynomial.pow_comp]
  · have he : localJac 6 9 U V = C j*x K^13 := u.equation
    rw [center,localJac_subst_y,he]; simp [y]

namespace Data

theorem chart (h : Data P Q R f J) : Chart P Q 2 3 3 2 8 :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,
    NinetyNine.start_power h.first h.monic.ne_zero h.root,
    NinetyNine.start_power h.second h.monic.ne_zero h.root,
    J,h.jn,by norm_num; exact h.equation⟩

open Polynomial in
theorem shift [CharZero K] (h : Data P Q R f J) (z : K) (hk : 3 < 2*f.rootMultiplicity z) :
    Chart (center z P) (center z Q) 2 3 3 2 (f.rootMultiplicity z) := by
  have hn := mt (comp_X_add_C_eq_zero_iff (t := z)).mp h.monic.ne_zero
  have he : (f.comp (X+C z)).rootMultiplicity 0 = f.rootMultiplicity z := by
    rw [order_comp h.monic.ne_zero (by rw [map_add,derivative_C]; simp),eval_add,
      eval_X,eval_C,zero_add]
  refine ⟨by decide,by decide,by decide,by decide,hk,by decide,NinetyNine.start_power ?_ hn he,
    NinetyNine.start_power ?_ hn he,J,h.jn,?_⟩
  · rw [border_center,h.first,pow_comp]
  · rw [border_center,h.second,pow_comp]
  · norm_num
    rw [center,localJac_subst_y,h.equation]
    simp [y]

variable [CharZero K] [IsAlgClosed K]

theorem small (h : Data P Q R f J) (hz : (border P).rootMultiplicity z ≤ 8) :
    (border P).rootMultiplicity z ≤ 2 := by
  rw [h.first,order_pow h.monic.ne_zero] at hz ⊢
  by_contra! hh
  have hl : 3 < 2*f.rootMultiplicity z := by omega
  have ht := (h.shift z hl).survives le_rfl
  rcases (show f.rootMultiplicity z = 2 ∨ f.rootMultiplicity z = 3 ∨ f.rootMultiplicity z = 4 by omega) with he|he|he <;>
    rw [he] at ht <;> revert ht <;> decide +kernel

theorem eight (h : Data P Q R f J) :
    Tie P Q 2 3 8 1 3 ∧ Cut 2 3 3 2 8 1 3 1 5 := by
  have hc := h.chart
  obtain ⟨a,b,t⟩ := hc.tie
  obtain ⟨d,e,u⟩ := hc.cut t
  rcases u.bound.eq_or_lt with he|he
  · have ht := u.critical_eq he hc.bound (by decide)
    obtain ⟨rfl,rfl⟩ := reduced_unique u.ap u.coprime (by decide : Nat.Coprime 1 3) (by omega)
    have hw := u.weight
    have hs := u.source
    rw [show d = 1 by omega,show e = 5 by omega] at u
    exact ⟨t,u⟩
  obtain ⟨H,hH⟩ := hc.split t u he
  obtain ⟨z,l,v,_,hw⟩ := hc.descend t u he hH (NinetyNine.no_pure hc (by decide) t u hH)
  exact absurd (v.accept (hw.survives v.smaller.le)) (by decide +kernel)

end Data
end J2.Eightfold
