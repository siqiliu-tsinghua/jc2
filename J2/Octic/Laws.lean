module

public import J2.Octic.Even

/-! # Constant negative rows and the degree of the last odd remainder -/

@[expose] public section
noncomputable section
namespace J2.Octic
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {J : K}
  {h a b c d e m : Polynomial K}

variable {g9 g8 g7 g6 g5 g4 g3 g2 g1 g0 : K}

structure Laws (h a b c d e : Polynomial K) (g6 g4 g2 : K) : Prop
    extends Degrees h a b c d e where
  one : (F a b d e g6 g4).natDegree = 0
  two : (T h a b c d e g6 g4 g2).natDegree = 0
  three : (G a b c d e g6 g4 g2 - 2*h*F a b d e g6 g4).natDegree = 0
  four : (fourth h a b c d e g6 g4 g2).natDegree = 0

theorem Laws.degreeG (g : Laws h a b c d e g6 g4 g2) : (G a b c d e g6 g4 g2).natDegree ≤ 4 := by
  have hh := g.dh
  have hf := g.one
  conv_lhs => rw [← sub_add_cancel (G a b c d e g6 g4 g2) (2*h*F a b d e g6 g4)]
  exact (natDegree_add_le ..).trans (max_le (by rw [g.three]; decide)
    (natDegree_mul_le.trans (by rw [hf,add_zero]; compute_degree; omega)))

variable [CharZero K]

theorem laws (g : Degrees h a b c d e) (v : Model Q h a b c d e J)
    (f : Positive Q h a b c d e 0 g8 0 g6 0 g4 0 g2 0 g0) : Laws h a b c d e g6 g4 g2 := by
  have h₁ := fixed v f
  simp only [first,map_zero,zero_mul,mul_zero,zero_add,add_zero] at h₁
  have h₂ : derivative (T h a b c d e g6 g4 g2) = 0 := by
    have he := identity2 f
    rw [v.source.1.slice_zero (by decide)] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (by norm_num)
  refine ⟨g,h₁,derivative_eq_zero.mp h₂,?_,?_⟩
  · have he := identity3 f
    rw [v.source.1.slice_zero (by decide)] at he
    simp only [third,map_zero,zero_mul,mul_zero,add_zero,derivative_eq_zero.mpr h₁] at he
    exact derivative_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left (by norm_num))
  · have he := identity4 f
    rw [v.source.1.slice_zero (by decide),h₂,mul_zero,add_zero] at he
    exact derivative_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left (by norm_num))

theorem Laws.e_small (g : Laws h a b c d e g6 g4 g2) : e.natDegree ≤ 2 := by
  obtain ⟨m,hm,hb,hc⟩ := g.origin
  have da := g.da
  have db := g.db
  have dd := g.dd
  have de := g.de
  have hg := g.degreeG
  by_contra! ht
  have he : e ≠ 0 := fun h => by rw [h,natDegree_zero] at ht; omega
  have hn : m ≠ 0 := fun h => by rw [h,natDegree_zero] at hm; omega
  have hd : d = 0 := by
    by_contra hud
    have hl : (160*m*d*e).natDegree ≤ 4 := by
      rw [show 160*m*d*e = (80*(b+d*m)+8*C g4)*e +
        (80*(c+e*m)-480*a^2-48*a*C g6+4*C g2)*d - G a b c d e g6 g4 g2 by
          unfold G M N; ring]
      generalize b+d*m = B at hb ⊢
      generalize c+e*m = D at hc ⊢
      compute_degree
      omega
    rw [natDegree_mul (mul_ne_zero (mul_ne_zero (by norm_num) hn) hud) he,
      natDegree_mul (mul_ne_zero (by norm_num) hn) hud,natDegree_mul (by norm_num) hn,
      natDegree_ofNat,hm] at hl
    omega
  subst d
  have hu := g.four
  have hf : F a b 0 e g6 g4 = 0 := by
    have hh := g.one
    simp only [F,mul_zero,add_zero] at hh ⊢
    by_contra hh'
    rw [natDegree_mul (left_ne_zero_of_mul hh') he] at hh
    omega
  have hm' : M b g4 = 0 := by
    have hh := g.three
    rw [hf,mul_zero,sub_zero,G,mul_zero,add_zero] at hh
    by_contra hne
    rw [natDegree_mul hne he] at hh
    omega
  have hv : (40*e^2).natDegree ≤ 5 := by
    rw [show 40*e^2 = fourth h a b c 0 e g6 g4 g2 +
        480*a^2*b+32*a^2*C g4+48*a*b*C g6-4*b*C g2 by unfold fourth; rw [hm']; ring]
    compute_degree
    omega
  rw [natDegree_mul (by norm_num) (pow_ne_zero _ he),natDegree_ofNat,natDegree_pow] at hv
  omega

theorem nonzero (g : Laws h a b c d e g6 g4 g2) (v : Model Q h a b c d e J)
    (f : Positive Q h a b c d e 0 g8 0 g6 0 g4 0 g2 0 g0) (hj : J ≠ 0) : F a b d e g6 g4 ≠ 0 := by
  intro h₀
  have hg := g.three
  rw [h₀,mul_zero,sub_zero] at hg
  have he := identity5 f
  rw [v.source.2,h₀,map_zero,derivative_eq_zero.mpr hg] at he
  simp only [mul_zero,add_zero] at he
  have ht : (fifth a b c d e g6 g4 g2).natDegree ≤ 7 := by
    have da := g.da
    have db := g.db
    have dc := g.dc
    have dd := g.dd
    have de := g.e_small
    unfold fifth
    compute_degree
    omega
  have hd := natDegree_derivative_le (fifth a b c d e g6 g4 g2)
  have dh := natDegree_derivative_le h
  have hh := g.dh
  have hu : (C J*X^7).natDegree ≤ 6 := by
    rw [he]
    generalize derivative (fifth a b c d e g6 g4 g2) = Z at hd ⊢
    generalize derivative h = H at dh ⊢
    compute_degree
    omega
  rw [natDegree_C_mul hj,natDegree_X_pow] at hu
  omega

end J2.Octic
