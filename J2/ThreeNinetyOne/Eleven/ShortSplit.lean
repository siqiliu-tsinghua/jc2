module

public import J2.ThreeNinetyOne.Eleven.ShortCubic

/-! # Separating the normalized degree seven factor -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Short

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic
local notation "L" => Good.linear

variable {δ : K} {P Q : Polynomial (ResidueField O)}

/-- A normalized degree seven factor and its cofactor. -/
structure Split (O : ValuationSubring K) (f r t : K[X]) : Prop where
  product : f = r*t
  one : r.coeff 0 = 1
  top : r.coeff 7 = 1
  degree : r.natDegree ≤ 7
  small : RedPoly O r (L 1^7)
  unit : t.coeff 0 = 1
  tail : RedPoly O t 1

theorem dilate_one (f : K[X]) : Good.dilate 1 f = f := by
  ext i
  rw [coeff_dilate,one_pow,mul_one]

theorem split [IsAlgClosed K] [CharP (ResidueField O) 7] (hf : RedPoly O f (L 1^7))
    (h₀ : f.coeff 0 = 1) :
    ∃ a r t, Red O a 1 ∧ Split O (Good.dilate a f) r t := by
  have hx : L (1:ResidueField O)^7 = (X-C (-1))^7*1 := by
    simp [Good.linear,sub_eq_add_neg,add_comm]
  obtain ⟨s,t,hs,hm,hd,hu,hv⟩ :=
    Local.isolate hf (pow_ne_zero 7 (Good.linear_ne _)) hx
  rw [← mul_one ((X-C (-1))^7),← hx] at hu
  have hc := hu.coeff 0
  simp [lin_coeff] at hc
  have hn := hc.ne one_ne_zero
  obtain ⟨a,ha,he⟩ := Septic.choose_scale (Red.one O) hc one_ne_zero
  rw [one_mul] at he
  refine ⟨a,C (s.coeff 0)⁻¹*Good.dilate a s,C (s.coeff 0)*Good.dilate a t,ha,
    ?_,?_,?_,(natDegree_C_mul_le ..).trans ((Good.dilate_degree ..).trans hd.le),?_,?_,?_⟩
  · rw [hs,map_mul,mul_mul_mul_comm,← map_mul C,inv_mul_cancel₀ hn,map_one,one_mul]
  · rw [coeff_C_mul,coeff_dilate,pow_zero,mul_one,inv_mul_cancel₀ hn]
  · have ht : s.coeff 7 = 1 := hd ▸ (show s.coeff s.natDegree = 1 from hm)
    rw [coeff_C_mul,coeff_dilate,ht,one_mul,he,inv_mul_cancel₀ hn]
  · simpa only [dilate_one,inv_one,map_one,one_mul] using
      (hc.inv one_ne_zero).const.mul (hu.dilate ha)
  · rw [coeff_C_mul,coeff_dilate,pow_zero,mul_one]
    simpa only [hs,coeff_zero_eq_eval_zero,eval_mul] using h₀
  simpa only [dilate_one,map_one,one_mul] using hc.const.mul (hv.dilate ha)

theorem prepare [IsAlgClosed K] [CharP (ResidueField O) 7] [CharZero K]
    (x : Lifted O f g h u v z F G H U V Z) (hf : F = L 1^7) :
    ∃ f g h v z r t, Lifted O f g h u v z F G H U V Z ∧ Split O f r t := by
  have h₀ : f.coeff 0 = 1 := by
    rw [← x.fourth.coeff (by decide),coeff_zero_eq_eval_zero,eval_pow,
      ← coeff_zero_eq_eval_zero,x.unit,one_pow]
  obtain ⟨a,r,t,ha,hs⟩ := split (hf ▸ x.small) h₀
  have ht := x.scale ha one_ne_zero
  rw [one_mul,one_pow,one_mul,dilate_one,dilate_one,dilate_one] at ht
  exact ⟨_,_,_,_,_,r,t,ht,hs⟩

theorem Split.inner [IsAlgClosed K] (hs : Split O f r t) (fr : Frame O f g δ P Q D) :
    RedPoly O (Good.dilate δ t) P := by
  have hr : RedPoly O (outer 7 δ r) (X^7) := by
    apply RedPoly.of_coeff
    intro i
    rcases lt_trichotomy i 7 with hi|rfl|hi
    · rw [coeff_X_pow,ite_eq_right (by omega)]
      exact below hs.small fr.nz fr.small hi
    · rw [coeff_X_pow_self,show (7:ℕ) = 0+7 from rfl,above fr.nz,pow_zero,one_mul,zero_add,hs.top]
      exact Red.one O
    have hd := (natDegree_C_mul_le (δ⁻¹^7) (Good.dilate δ r)).trans
      ((Good.dilate_degree ..).trans hs.degree)
    rw [outer,coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi),coeff_X_pow,ite_eq_right (by omega)]
    exact Red.zero O
  have hn := pow_ne_zero 7 (X_ne_zero (R:=ResidueField O))
  obtain ⟨F,hF,he⟩ := hr.cancel (g:=Good.dilate δ t) hn fr.left
    (by rw [hs.product,outer,outer,map_mul,mul_assoc])
  rwa [mul_left_cancel₀ hn he]

end Short

end J2.ThreeNinetyOne.Eleven
