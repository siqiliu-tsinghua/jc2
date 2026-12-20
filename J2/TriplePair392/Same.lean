module

public import J2.TriplePair392.Separate

/-! # The two normalized ends have the same root and the same scale -/

@[expose] public section
noncomputable section
namespace J2.TriplePair392
open scoped Classical

variable {K : Type*} [Field K] {x y z u v w r s a b c d t κ η : K}

private theorem two_quadratics {a b c d e f : K} (hu : u ≠ 0)
    (h : a*u^2 + d*(u*v) - c*v^2 = 0) (k : b*u^2 + f*(u*v) - e*v^2 = 0) :
    (a*e-b*c)^2 + (d*e-f*c)*(a*f-b*d) = 0 := by
  have h1 : (a*e-b*c)*u + (d*e-f*c)*v = 0 := by
    apply (mul_eq_zero.mp (show u*((a*e-b*c)*u + (d*e-f*c)*v) = 0 by
      linear_combination e*h - c*k)).resolve_left hu
  have h2 : (a*f-b*d)*u^2 + (d*e-f*c)*v^2 = 0 := by
    linear_combination f*h - d*k
  apply mul_left_cancel₀ (pow_ne_zero 2 hu)
  linear_combination ((a*e-b*c)*u - (d*e-f*c)*v)*h1 + (d*e-f*c)*h2

variable [CharZero K] {p q p' q' : Row K}

theorem EndData.same_root (h : EndData p q x u v) (k : EndData p' q' y v u)
    (hu : u ≠ 0) (hp : ∀ i, p i 0 = p' i 0) (hq : ∀ i, q i 0 = q' i 0) : x = y := by
  by_cases ha : p 8 0 = 0
  · apply resultant_inj h.root k.root
    have t := h.flat ha
    have z := k.flat ((hp 8).symm.trans ha)
    unfold resultant
    apply two_quadratics (v := v) hu
    · linear_combination -t.get1 + z.get1 + hp 4
    · linear_combination -t.get2 + z.get2 + hq 8
  · apply ratio_inj h.root k.root
    apply mul_right_cancel₀ ha
    rw [← h.first.get3,hp 8,← k.first.get3,hq 12]

theorem EndData.same_scale (h : EndData p q x u v) (k : EndData p' q' x v u)
    (hu : u ≠ 0) (he : flux x*u^7 = flux x*v^7)
    (hp : ∀ i, p i 0 = p' i 0) (hq : ∀ i, q i 0 = q' i 0) : u = v := by
  have hd := (h.diff k (hp 8) (hp 6) (hq 10)).get1
  have h2 : u^2 = v^2 := by
    apply mul_left_cancel₀ (s1_ne h.root)
    linear_combination -hd + hp 4
  have h7 := mul_left_cancel₀ h.nonzero he
  apply mul_left_cancel₀ (pow_ne_zero 6 hu)
  calc
    u^6 * u = v^7 := by rw [← pow_succ]; exact h7
    _ = (v^2)^3 * v := by ring
    _ = u^6 * v := by rw [← h2]; ring

end J2.TriplePair392
