module

public import J2.ThreeNinetyOne.Eleven.SepticPattern

/-! # Dividing out the common scale of the two velocities -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent
variable {tall : Bool}

theorem proportional (y : Lifted O f g h u v z F G H U V Z)
    (hd : d ≠ 0) (hu : u = d*a) (hv : v = d*b) (hi : i < 9) (hj : j < 9) :
    high3 h.coeff j*Single.divided h.coeff a b z d (3+i) -
      Single.divided h.coeff a b z d (3+j)*high3 h.coeff i = 0 := by
  obtain ⟨r,s,k,hk,hn⟩ := y.third
  have ha := third_rows y.unit hk hi
  have hb := third_rows y.unit hk hj
  rw [hu,hv,Single.divided_eq] at ha hb
  apply mul_left_cancel₀ (mul_ne_zero hn hd)
  linear_combination high3 h.coeff j*ha-high3 h.coeff i*hb

variable [CharP (ResidueField O) 7]

theorem divided_pattern (y : Lifted O f g h u v z F G H U V Z)
    (hh : Match (Red O) 49 h.coeff (model (ResidueField O) tall))
    (hz : Z ≠ 0) (hd : d ≠ 0) (hr : Red O d 0) (ha : Red O a A)
    (hu : u = d*a) (hv : v = d*1) : Pattern O tall 9 (high3 h.coeff) := by
  have hn : 4*(1:ResidueField O)*(-Z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (char_ne 4 (by decide)) one_ne_zero) (neg_ne_zero.mpr hz)
  refine pattern_of_ratio (T:=fun i => Single.divided h.coeff a 1 z d (3+i)) ?_
    hn (fun _ hi => proportional y hd hu hv hi (by decide))
  intro i hi
  have he := Single.red_divided hh ha (Red.one O) y.rz hr (3+i) (by omega)
  rw [Single.divided,Single.divided,third tall A 1 Z hi,third tall A 1 0 hi] at he
  convert he using 1
  · rfl
  ring

theorem divide (y : Lifted O f g h u v z F G H U V Z)
    (hh : Match (Red O) 49 h.coeff (model (ResidueField O) tall))
    (hv : V = 0) (hz : Z ≠ 0) :
    Pattern O tall 9 (high3 h.coeff) ∨ Red O (v/u) 0 := by
  by_cases hb : v = 0
  · exact .inr (by rw [hb,zero_div]; exact Red.zero O)
  by_cases ha : u/v ∈ O
  · obtain ⟨A,hr⟩ := Red.exists_of_mem ha
    exact .inl (divided_pattern y hh hz hb (hv ▸ y.rv) hr
      (mul_div_cancel₀ u hb).symm (mul_one _).symm)
  right
  simpa only [inv_div] using Red.reciprocal ha

omit [CharP (ResidueField O) 7] in
theorem third_scale (y : Lifted O f g h u v z F G H U V Z)
    (hi : i < 9) (hj : j < 9) :
    high3 h.coeff j*Single.divided h.coeff 1 (v/u) z u (3+i) -
      Single.divided h.coeff 1 (v/u) z u (3+j)*high3 h.coeff i = 0 :=
  proportional y y.nonzero (mul_one _).symm (mul_div_cancel₀ v y.nonzero).symm hi hj

end Septic

end J2.ThreeNinetyOne.Eleven
