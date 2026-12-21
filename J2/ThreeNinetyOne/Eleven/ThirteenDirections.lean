module

public import J2.ThreeNinetyOne.Eleven.ThirteenMean
public import J2.ThreeNinetyOne.Eleven.ThirteenBeta

/-! # Remaining directions after reduction of the mean and the third response -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

/-- The three remaining directions of the two velocities and the squared separation. -/
def Directions (u v z : K) : Prop :=
  (u = 0 ∧ v ≠ 0 ∧ z = 0) ∨
  (u ≠ 0 ∧ u = v ∧ z = 0) ∨
  (u ≠ 0 ∧ v = 2*u ∧ z ≠ 0 ∧ z^2 = u^2*z + u^4)

variable [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 7]
    (y : Window O h p q d z a b A B D Z)
include y

theorem Window.split : D ≠ 0 ∧ Directions (D*A) (D*B) Z := by
  have hm := y.center
  by_cases hz : Z = 0
  · have hd := y.live.resolve_right (not_ne_iff.mpr hz)
    refine ⟨hd,?_⟩
    by_cases ha : A = 0
    · have hb := y.active.resolve_left (not_ne_iff.mpr ha)
      exact .inl ⟨by rw [ha,mul_zero],mul_ne_zero hd hb,hz⟩
    simp only [hz,mul_zero,zero_mul,add_zero,zero_pow,OfNat.ofNat_ne_zero,ne_eq,
      not_false_eq_true,sub_zero] at hm
    have he := sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left
      (mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ ha)))
    exact .inr (.inl ⟨mul_ne_zero hd ha,congrArg (D*·) he,hz⟩)
  have ht := (mul_eq_zero.mp y.beta_zero).resolve_right hz
  have h₇ : (7:ResidueField O) = 0 := CharP.cast_eq_zero _ 7
  have hb : B = 2*A := by
    have he : 2*(B-2*A) = 0 := by linear_combination ht-A*h₇
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (char_ne 2 (by decide)))
  have ha : A ≠ 0 := by
    intro h
    exact y.active.resolve_left (not_ne_iff.mpr h) (by rw [hb,h,mul_zero])
  rw [hb] at hm
  have hq : Z^2 = (D*A)^2*Z+(D*A)^4 := by
    apply mul_left_cancel₀ ha
    linear_combination hm+(A*(D^2*A^2*Z+Z^2))*h₇
  have hd : D ≠ 0 := by
    intro h
    simp [h,hz] at hq
  exact ⟨hd,.inr (.inr ⟨mul_ne_zero hd ha,by rw [hb]; ring,hz,hq⟩)⟩

omit y in
theorem Setup.directions (y : Setup O f g h u v z c e U V Z) : Directions U V Z := by
  obtain ⟨_,_,_,_,_,_,_,_,w,rfl,rfl⟩ := window y
  exact w.split.2

end Thirteen

end J2.ThreeNinetyOne.Eleven
