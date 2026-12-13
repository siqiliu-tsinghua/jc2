module

public import J2.OneSixtyFive.SevenClock
public import J2.NinetyNine.EightEntry

/-! # The normalized column with one sevenfold root and two simple roots -/

@[expose] public section
noncomputable section
namespace J2.OneSixtyFive.Seven
open Residue

variable {K : Type*} [Field K] {P Q R H : Plane K} {f : Polynomial K} {J z : K}

structure Data (P Q R : Plane K) (f : Polynomial K) (J : K) : Prop where
  table : Table P Q R 27 45 4
  monic : f.Monic
  deg : f.natDegree = 9
  root : f.rootMultiplicity 0 = 7
  clock : ∃ S, Clock 2 3 f S 1
  first : border P = f^3
  second : border Q = f^5
  jn : J ≠ 0
  equation : localJac 9 15 P Q = MvPolynomial.C J*x K^22

theorem Data.source (h : Data P Q R f J) : Source P Q 9 15 2 :=
  ⟨J,by norm_num; exact h.equation⟩

theorem Data.reverse (h : Data P Q R f J) :
    Source (invert 4 27 P) (invert 4 45 Q) 99 165 2 :=
  h.table.source h.source (by decide) (by decide) (by decide)

open MvPolynomial in
theorem input [CharZero K] (h : Branch P Q H z 33 3 5 24 9 3 1 3 2 7) :
    ∃ U V W : Plane K, ∃ g : Polynomial K, ∃ j : K, Data U V W g j := by
  obtain ⟨U,V,W,g,j,u,hr,_⟩ := Poles.input h (γ := 4) rfl rfl
  let a := z^3
  have hp : Bound (dir 1 4) (center a U) (27*4) :=
    u.table.first.subst (bound_x _ _) (bound_center (by decide) a)
  have hq : Bound (dir 1 4) (center a V) (45*4) :=
    u.table.second.subst (bound_x _ _) (bound_center (by decide) a)
  have hm : MonicY (center a U) 27 :=
    ⟨shift_bound u.table.monic.bound _,(shift_slice u.table.monic.bound _).trans u.table.monic.top⟩
  obtain ⟨S,hs⟩ := table hm (by decide) (by decide : 0 < 4) hp (n := 45) hq
  refine ⟨_,_,S,g.comp (Polynomial.X+Polynomial.C a),j,hs,
    u.monic.comp (Polynomial.monic_X_add_C _) (by simp),?_,?_,?_,?_,?_,u.jn,?_⟩
  · rw [Polynomial.natDegree_comp,Polynomial.natDegree_X_add_C,mul_one,u.degree]
  · rw [order_comp u.monic.ne_zero (by simp),Polynomial.eval_add,Polynomial.eval_X,
      Polynomial.eval_C,zero_add]
    exact hr
  · obtain ⟨T,hT⟩ := u.clock
    exact ⟨_,translated hT a⟩
  · rw [border_center,u.first,Polynomial.pow_comp]
  · rw [border_center,u.second,Polynomial.pow_comp]
  · have he : localJac 9 15 U V = C j*x K^22 := u.equation
    rw [center,localJac_subst_y,he]; simp [y]

namespace Data

theorem chart (h : Data P Q R f J) : Chart P Q 3 5 3 2 7 :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,
    NinetyNine.start_power h.first h.monic.ne_zero h.root,
    NinetyNine.start_power h.second h.monic.ne_zero h.root,
    J,h.jn,by norm_num; exact h.equation⟩

open Polynomial in
theorem shift [CharZero K] (h : Data P Q R f J) (z : K) (hk : 3 < 2*f.rootMultiplicity z) :
    Chart (center z P) (center z Q) 3 5 3 2 (f.rootMultiplicity z) := by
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


theorem small (h : Data P Q R f J) (hz : z ≠ 0) : f.rootMultiplicity z ≤ 1 := by
  have hh : 7+f.rootMultiplicity z ≤ 9 := by
    obtain ⟨g,hg,hn⟩ := order_factor h.monic.ne_zero 0
    rw [h.root,map_zero,sub_zero] at hg
    have gm := (Polynomial.monic_X.pow 7).of_mul_monic_left (show (_*g).Monic by rw [← hg]; exact h.monic)
    have hd := h.deg
    have hu : ((Polynomial.X:Polynomial K)^7).rootMultiplicity z = 0 :=
      Polynomial.rootMultiplicity_eq_zero (by simp [hz])
    rw [hg,(Polynomial.monic_X.pow 7).natDegree_mul gm,Polynomial.natDegree_X_pow] at hd
    rw [hg,Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.monic_X.pow 7).ne_zero gm.ne_zero),hu]
    have := order_le_degree g z
    omega
  by_contra! hl
  have ht := (h.shift z (by omega)).survives le_rfl
  rw [show f.rootMultiplicity z = 2 by omega] at ht
  revert ht
  decide +kernel

theorem seven (h : Data P Q R f J) : Tie P Q 3 5 7 2 5 := by
  obtain ⟨U,V,path,_,t⟩ := h.chart.forced (by decide +kernel)
    (by decide : Nat.Coprime 2 5) (by decide)
  obtain ⟨rfl,rfl⟩ := path.trivial h.chart (by decide)
  exact t

omit [CharZero K] [IsAlgClosed K] in
theorem monicQ (h : Data P Q R f J) : MonicY Q 45 :=
  ⟨h.table.second.axis_of_level (by decide),
    Double.monic_slice (m := 9) (n := 5) (γ := 4) h.table.second h.second h.monic h.deg⟩

end Data
end J2.OneSixtyFive.Seven
