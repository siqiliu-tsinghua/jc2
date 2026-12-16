module

public import J2.CoupledNines.Response
public import J2.CoupledNines.Pair

/-! # Both possible common indices contradict the sixth-degree clock -/

@[expose] public section
noncomputable section
namespace J2.CoupledNines
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] {P Q H R T U V W : Plane K} {f g F G L S : K[X]}
    {u v w z a b c d p q x y t J : K} {i j k m n : ℕ}

variable [CharZero K]

theorem power_conflict (ha : a ≠ 0) (hb : b ≠ 0) (he : a^2+b^2 = -10*a*b)
    (hh : a^8 = b^8) : False := by
  have hl : a^2+b^2 ≠ 0 := by rw [he]; simp [ha,hb]
  have hm : a^4+b^4 ≠ 0 := by
    rw [show a^4+b^4 = 98*a^2*b^2 by linear_combination (a^2+b^2-10*a*b)*he]
    simp [ha,hb]
  have hs : a^2 = b^2 := by
    apply mul_right_cancel₀ (mul_ne_zero hl hm)
    linear_combination hh
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
  · rw [h] at he
    exact pow_ne_zero 2 hb (by linear_combination he/12)
  rw [h] at he
  exact pow_ne_zero 2 hb (by linear_combination -he/8)

theorem paired_fifths (hJ : J ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (he : a^2+b^2 = -10*a*b)
    (h₁ : 4*w^4*(u*a^3*d) = -(2*J))
    (h₂ : 4*(-w)^4*(u*b^3*t) = -(2*J))
    (hg : 160*d^5*(v*a^10) = -243*(4*J)*(u*a^3))
    (hh : 160*t^5*(v*b^10) = -243*(4*J)*(u*b^3)) : False := by
  have hw : w ≠ 0 := by intro hz; simp [hz,hJ] at h₁
  have h₃ : a^3*d = b^3*t := by
    apply mul_left_cancel₀ (show 4*w^4*u ≠ 0 by simp [hw,hu])
    linear_combination h₁-h₂
  have h₄ : d^5*a^7 = t^5*b^7 := by
    apply mul_left_cancel₀ (show 160*v*a^3*b^3 ≠ 0 by simp [ha,hb,hv])
    linear_combination b^3*hg-a^3*hh
  apply power_conflict ha hb he
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 5 hd) (pow_ne_zero 7 ha))
  linear_combination congrArg (fun x => x^5) h₃-b^8*h₄

variable [IsAlgClosed K]

theorem excludeRamified (h : Face 2 3 12 3 24 P Q f J) (s : Orders f b p q 9 3)
    (hi : Index 2 3 12 57 P Q f 32) (hv : AtIndex P Q 48 180 13 0) : False := by
  obtain ⟨S,hS⟩ := h.clock
  have he := s.spacing h.monic h.degree hS
  obtain ⟨w,hw,hw'⟩ := opposite h s hv
  obtain ⟨F,G,e,t,l⟩ := hi.witness
  obtain ⟨x,hx,qx,ex⟩ := response h s.zero hi e t l hw
  obtain ⟨y,hy,qy,ey⟩ := response h s.other hi e t l hw'
  have hd := l.degree
  rw [h.degree] at hd
  obtain ⟨u,hu,hu₀,hu₁⟩ := s.amplitudes rfl h.monic.ne_zero h.degree
  obtain ⟨v,hv,hv₀,hv₁⟩ := (s.companion (n := 10) l (by decide) rfl).amplitudes rfl t.ne (by omega)
  rw [hu₀] at qx ex
  rw [hu₁] at qy ey
  rw [hv₀] at ex
  rw [hv₁] at ey
  exact paired_fifths h.jn hu hv (neg_ne_zero.mpr (mul_ne_zero s.left s.right))
    (mul_ne_zero (sub_ne_zero.mpr s.bp) (sub_ne_zero.mpr s.bq)) hx he qx qy ex ey


theorem resolved (h : Face 2 3 12 3 24 P Q f J) (s : Orders f b p q 9 3)
    (hv : AtIndex P Q 48 180 13 0) : False := by
  obtain ⟨i,hi⟩ := CommonRow.index h (z := 0) (by rw [s.zero]; decide)
    (by rw [s.zero]; decide)
  by_cases he : i = 52
  · subst i
    exact exclude h s hi hv
  obtain ⟨rfl,_⟩ := alternative h s.zero hi he
  exact excludeRamified h s hi hv

end J2.CoupledNines
