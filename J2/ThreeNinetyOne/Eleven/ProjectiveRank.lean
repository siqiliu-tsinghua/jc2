module

public import J2.ThreeNinetyOne.Eleven.ProjectiveMatrix

/-! # Two minors exclude every projective direction -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

open IsLocalRing DoubleMinus
namespace DoublePlus

variable {K : Type*} [Field K] {O : ValuationSubring K}
  {f g h r s w : K[X]} {b c d e p q t : K} {n i j k m : ℕ}
  {F G H R S W : Polynomial (ResidueField O)} {a y z E P Q : ResidueField O}


theorem minor_vanish {r s a b x y : K} (h : x ≠ 0 ∨ y ≠ 0)
    (hr : r*x+s*y = 0) (ha : a*x+b*y = 0) : r*b-a*s = 0 := by
  rcases h with hx|hy
  · apply mul_right_cancel₀ hx
    linear_combination b*hr-s*ha
  apply mul_right_cancel₀ hy
  linear_combination r*ha-a*hr

theorem projective_minors [CharP K 7] {B D : K} (hn : B ≠ 0 ∨ D ≠ 0)
    (h₁ : (B^2+2*B*D-3*D^2)*d+(2*B^2-2*B*D-2*D^2)*e = 0)
    (h₂ : (3*B^2-2*B*D-D^2)*d+(-2*B^2+B*D-2*D^2)*e = 0)
    (h₃ : (-D^2)*d+(2*B^2+3*D^2)*e = 0) : d = 0 ∧ e = 0 := by
  by_contra! ht
  have hu : d ≠ 0 ∨ e ≠ 0 := or_iff_not_imp_left.mpr fun h => ht (not_not.mp h)
  have hm := minor_vanish hu h₁ h₂
  have hk := minor_vanish hu h₁ h₃
  have h₇ : (7:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 7
  have hd : D^7 = 0 := by
    linear_combination (3*B^3+B^2*D-3*B*D^2+D^3)*hm +
      (-2*B^3+B^2*D-2*B*D^2-D^3)*hk +
      (4*B^7-B^6*D-9*B^5*D^2+11*B^4*D^3-5*B^2*D^5+B*D^6-2*D^7)*h₇
  have hz := eq_zero_of_pow_eq_zero hd
  apply hn.resolve_right (not_not.mpr hz)
  apply eq_zero_of_pow_eq_zero (n:=4)
  subst D
  linear_combination -hm - B^4*h₇

set_option maxHeartbeats 900000 in
theorem projective_rank [CharP K 7] {B D : K} (hn : B ≠ 0 ∨ D ≠ 0) :
    ¬ system 6 (projected B D) (fun i => projected B D i 4) := by
  rintro ⟨x,y,z,d,e,ha,h⟩
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  have h₃ := h 3 (by decide)
  have h₄ := h 4 (by decide)
  have h₅ := h 5 (by decide)
  norm_num [projected,render,projectiveTable,shift,List.getElem?_cons] at h₀ h₁ h₂ h₃ h₄ h₅
  replace h₂ := mul_eq_zero.mpr h₂
  have h₇ : (7:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 7
  have hd : d = 0 ∧ e = 0 := by
    apply projective_minors hn
    · linear_combination h₃-D*h₀+2*D*h₁-D*h₂+(D*x-D^2*d-D^2*e)*h₇
    · linear_combination h₄+3*D*h₀-D*h₁+D*h₂+(B*D*d+D^2*e)*h₇
    linear_combination h₅-D*h₀+3*D*h₁+3*D*h₂+(D*x+D*y-2*D*z-D^2*d-D^2*e)*h₇
  obtain ⟨rfl,rfl⟩ := hd
  have hz : z = 0 := by linear_combination -3*h₂+z*h₇
  have hy : y = 0 := by linear_combination -h₀+hz
  have hx : x = 0 := by linear_combination 2*h₁+4*hy-6*hz+x*h₇
  simp [Active,hx,hy,hz] at ha

end DoublePlus

end J2.ThreeNinetyOne.Eleven
