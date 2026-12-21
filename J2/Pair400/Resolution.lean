module

public import J2.Pair400.Ray
public import J2.TwoTwenty.Scalar
public import J2.TwoTwenty.Root

/-! # 第二修正源的平移和首三行的标量表示 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial TwoTwenty
open scoped Classical

variable {K : Type*} [Field K] {a b c d e u v w t z J : K}
    {f g k l F G H I U V W Z : K[X]} {i j r s m n N : ℕ}

open GD
variable {T : K[X]}

/-- The bottom three rows after dividing out the two leading scales. -/
structure Angle (a J : K) (f g F G H I : K[X]) : Prop where
  pure : Pure 3 4 f g J
  first : linear 3 4 1 f g F G = 0
  second : linear 3 4 2 f g H I + pair 3 4 1 1 F G = -7*(C (a^2)*X)*(C J*X^31)
  lead : F.coeff 0 = 3
  dF : F.natDegree ≤ 14
  dG : G.natDegree ≤ 19
  dH : H.natDegree ≤ 14
  dI : I.natDegree ≤ 19

def shift (a : K) : K[X] := C (7/5*a^2)*X

def moved (a : K) (f H : K[X]) := H+3*shift a*f

theorem add_vertical (A f g H I : K[X]) :
    linear 3 4 2 f g (H+3*A*f) (I+4*A*g) =
      linear 3 4 2 f g H I+5*A*theta 4 3 f g := by
  have he := TwoTwenty.vertical 3 4 A f g
  push_cast at he
  simp only [linear,TwoTwenty.pair,GD.radial,map_add,mul_add] at he ⊢
  linear_combination he

variable [CharZero K]

theorem Angle.frame (h : Angle a J f g F G H I) :
    LocalFrame 3 4 0 J f g F G (moved a f H) (I+4*shift a*g) := by
  have hd (p : K[X]) (v : K) : (C v*shift a*p).natDegree ≤ 1+p.natDegree :=
    natDegree_mul_le.trans (Nat.add_le_add_right
      ((natDegree_C_mul_le ..).trans ((natDegree_C_mul_le ..).trans_eq natDegree_X)) _)
  have hH : (moved a f H).natDegree ≤ 14 := by
    have hs := hd f 3
    rw [map_ofNat,h.pure.df] at hs
    exact (natDegree_add_le ..).trans (max_le h.dH hs)
  refine ⟨⟨h.pure,by simp [h.first],?_⟩,by decide,by simpa using h.lead,h.dF,h.dG,
    hH.trans (by decide),?_,?_,by omega⟩
  · rw [moved,add_vertical,h.pure.eqn,shift]
    have hs : C (7/5*a^2) = C (7/5:K)*C (a^2) := map_mul ..
    have hx : 5*C (7/5:K) = (7:K[X]) := by
      rw [← map_ofNat C 5,← map_mul,mul_div_cancel₀ _ (by norm_num : (5:K) ≠ 0),map_ofNat]
    rw [hs,map_zero]
    linear_combination h.second + C (a^2)*X*(C J*X^31)*hx
  · have hs := hd g 4
    rw [map_ofNat,h.pure.dg] at hs
    exact (natDegree_add_le ..).trans ((max_le h.dI hs).trans (by decide))
  · intro _
    simp [coeff_eq_zero_of_natDegree_lt (hH.trans_lt (by decide : 14 < 15))]

/-- Data of the first two corrections, restricted to the P side. -/
structure Resolved (f F H : K[X]) (u : K) (T : K[X]) : Prop where
  first : F = action 3 (horizontal u) (verticalPart u) f
  deg : T.natDegree ≤ 22
  second : 5*X^21*remainder 3 0 (horizontal u) (verticalPart u) f F H =
    operator 3 5 0 f T

theorem Angle.resolve (h : Angle a J f g F G H I) :
    ∃ u T, Resolved f F (moved a f H) u T := by
  obtain ⟨G',I',hn,hz⟩ := h.frame.normalize
  obtain ⟨U,V,hv⟩ := hn.vector hz
  obtain ⟨T,ht,hs⟩ := hn.second_vector hv
  have hl : T.coeff 23 = 0 := by
    have he := hn.last hv ht hs
    linear_combination he/2
  have hd : T.natDegree ≤ 22 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    by_cases he : j = 23
    · exact he.symm ▸ hl
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨hu,hw⟩ := hn.coordinates hv
  simp only [zero_div,map_zero,zero_mul,add_zero] at hw
  refine ⟨U.coeff 1,T,?_,hd,?_⟩
  · rw [← hw,← hu,hv.one]
  rw [← hw,← hu,hs]
theorem transport_tilt (k : K[X]) (u : K) :
    transportRoot k (horizontal u) (verticalPart u) = tilt 1 u k := by
  have he : C (9*u/2) = C u * C (9/2:K) := by rw [← map_mul]; congr 1; ring
  rw [transportRoot,horizontal,verticalPart,tilt,beam,he,map_one]
  ring

theorem Resolved.tilted (h : Resolved f F H u T) (hk : Jet 1 3 31 f k) :
    Agree 31 F (3*k^2*tilt 1 u k) := by
  have hh := hk.congr.symm
  rw [pow_one] at hh
  have ht : Agree 31 F (action 3 (horizontal u) (verticalPart u) (k^3)) := by
    rw [h.first,action,action]
    exact ((Agree.refl _).mul hh).sub ((Agree.refl _).mul hh.radial)
  rw [action_root 2,transport_tilt] at ht
  norm_num at ht
  exact ht

theorem Resolved.variance (h : Resolved f F H u T) :
    (↑(3:ℕ):K[X])*f*operator 3 5 0 f T + X^21*centered 3 0 (horizontal u) (verticalPart u) f =
      25*X^21*(6*f*H-2*F^2) := by
  have hv : 6*verticalPart u = GD.radial (horizontal u) + 26*horizontal u := by
    have h₁ : 6*C (9*u/2) = 27*C u := by
      rw [← map_ofNat C 6,← map_ofNat C 27,← map_mul,← map_mul]; congr 1; ring
    have h₂ : 26*C (3/13:K) = 6 := by
      rw [← map_ofNat C 26,← map_mul,← map_ofNat C 6]; congr 1; norm_num
    simp only [horizontal,verticalPart,GD.radial,map_add,derivative_C,derivative_C_mul,
      derivative_X,mul_one,zero_add]
    linear_combination X*h₁ - h₂
  have hc := center_formula (δ := (0:K)) (r := 3) (f := f) (F := F) (H := H) (T := T) hv
    (by simpa using h.first) (by simpa using h.second)
  norm_num [adjust] at hc ⊢
  exact hc

end J2.Pair400
