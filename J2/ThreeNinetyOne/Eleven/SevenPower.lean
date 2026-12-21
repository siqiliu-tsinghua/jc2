module

public import J2.ThreeNinetyOne.Eleven.Binary

/-! # Taking a difference of two powers before reduction -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

open IsLocalRing
namespace DoubleMinus

variable {K : Type*} [Field K] {O : ValuationSubring K}
  {f g h r t B w : K[X]} {b p d j : K} {n i k l : ℕ}
  {F G H R T U W : Polynomial (ResidueField O)} {a c y : ResidueField O}


theorem red_scaled_pow (hf : RedPoly O f F) (hg : RedPoly O g F)
    (hd : RedPoly O (C d*(f-g)) R) (n : ℕ) :
    RedPoly O (C d*(f^n-g^n)) ((n:Polynomial (ResidueField O))*F^(n-1)*R) := by
  induction n with
  | zero =>
    simp only [pow_zero,sub_self,mul_zero,Nat.cast_zero,zero_mul]
    simpa only [sub_self] using (RedPoly.one O).sub (RedPoly.one O)
  | succ n ih =>
    rw [show C d*(f^(n+1)-g^(n+1)) = C d*(f^n-g^n)*f+g^n*(C d*(f-g)) by ring,
      Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,
      show ((n:Polynomial (ResidueField O))+1)*F^n*R =
        (n:Polynomial (ResidueField O))*F^(n-1)*R*F+F^n*R by
        cases n with
        | zero => simp
        | succ n => rw [Nat.add_sub_cancel,pow_succ]; ring]
    exact (ih.mul hf).add ((hg.pow n).mul hd)

theorem seventh (hh : RedPoly O h H) :
    ∃ w W, RedPoly O w W ∧ (1+h)^7 = 1+h^7+7*w := by
  refine ⟨_,_,(hh.mul ((RedPoly.one O).add hh)).mul
    ((((RedPoly.one O).add hh).add (hh.pow 2)).pow 2),?_⟩
  ring

theorem affine_power (hg : RedPoly O g G) (hr : RedPoly O r R) (n : ℕ) :
    ∃ w W, RedPoly O w W ∧ (g+7*r)^n = g^n+7*w := by
  induction n with
  | zero =>
    refine ⟨_,_,hg.sub hg,?_⟩
    ring
  | succ n ih =>
    obtain ⟨w,W,hw,he⟩ := ih
    refine ⟨_,_,((hg.pow n).mul hr).add (hw.mul (hg.add ((RedPoly.ofNat O 7).mul hr))),?_⟩
    rw [pow_succ,he]
    ring

theorem lift_basic (hh : RedPoly O h H) (h₀ : h.coeff 0 = 1) :
    ∃ w W, RedPoly O w W ∧ Agree 49 (h^49) (1+7*w) := by
  have hv := hh.sub (RedPoly.one O)
  obtain ⟨r,R,hr,he⟩ := seventh hv
  obtain ⟨s,S,hs,he'⟩ := seventh (hv.pow 7)
  obtain ⟨t,T,ht,he''⟩ := affine_power ((RedPoly.one O).add (hv.pow 7)) hr 7
  have he₇ : h^7 = 1+(h-1)^7+7*r := by rwa [show 1+(h-1) = h by ring] at he
  have he₄₉ : h^49 = 1+(h-1)^49+7*(s+t) := by
    rw [show 49 = 7*7 from rfl,pow_mul,he₇,he'',he',pow_mul]; ring
  have hz : X ∣ h-1 := X_dvd_iff.mpr (by rw [coeff_sub,h₀,coeff_one_zero,sub_self])
  have ha : Agree 49 (h^49) (1+7*(s+t)) := by
    rw [Agree,he₄₉,show 1+(h-1)^49+7*(s+t)-(1+7*(s+t)) = (h-1)^49 by ring]
    exact pow_dvd_pow_of_dvd hz _
  exact ⟨_,_,hs.add ht,ha⟩

theorem lift_forty_nine (hh : RedPoly O h H) (h₀ : h.coeff 0 = 1) :
    ∃ w W, RedPoly O w W ∧ Agree 49 (h^147) (1+7*w) := by
  obtain ⟨u,U,hu,ha⟩ := lift_basic hh h₀
  obtain ⟨w,W,hw,he₃⟩ := affine_power (RedPoly.one O) hu 3
  rw [one_pow] at he₃
  refine ⟨w,W,hw,?_⟩
  rw [show 147 = 49*3 from rfl,pow_mul,← he₃]
  exact ha.pow 3

end DoubleMinus

end J2.ThreeNinetyOne.Eleven
