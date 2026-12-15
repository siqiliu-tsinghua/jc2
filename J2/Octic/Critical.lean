module

public import J2.Octic.Rigid

/-! # The derivative of the quadratic coefficient forces a common critical fiber -/

@[expose] public section
noncomputable section
namespace J2.Octic
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {J : K}
  {h a b c d e m : Polynomial K}

variable {g9 g8 g7 g6 g5 g4 g3 g2 g1 g0 : K}

variable [CharZero K]

theorem differential (g : Laws h a b c d e g6 g4 g2) (hf : F a b d e g6 g4 ≠ 0) :
    L a g6*derivative e+80*d*derivative b = 0 ∧
    L a g6*derivative c+M b g4*derivative b-160*d^2*derivative h+
      80*d*derivative e = 0 ∧
    80*e*derivative b+M b g4*derivative e+80*d*derivative c-
      2*F a b d e g6 g4*derivative h = 0 := by
  have ha := derivative_eq_zero.mpr (g.constants hf).2.2
  have hd := derivative_eq_zero.mpr (g.degrees hf).1
  have h₁ := derivative_eq_zero.mpr g.one
  have h₂ := derivative_eq_zero.mpr g.two
  have h₃ := derivative_eq_zero.mpr g.three
  rw [derivative_sub,derivative_mul,h₁] at h₃
  norm_num [F,L,M,N,G,T,derivative_mul,derivative_pow,map_ofNat,ha,hd] at h₁ h₂ h₃ ⊢
  exact ⟨by linear_combination h₁,by linear_combination h₂,by linear_combination h₃⟩

theorem eliminate (g : Laws h a b c d e g6 g4 g2) (hf : F a b d e g6 g4 ≠ 0) :
    L a g6*(2*L a g6*F a b d e g6 g4-12800*d^3)*derivative h =
      80*(L a g6*F a b d e g6 g4-3*L a g6*d*M b g4+6400*d^3)*derivative b := by
  obtain ⟨h₁,h₂,h₃⟩ := differential g hf
  unfold F at *
  linear_combination -L a g6^2*h₃ + 80*L a g6*d*h₂ + (L a g6*M b g4-6400*d^2)*h₁

theorem determinant (g : Laws h a b c d e g6 g4 g2) (hf : F a b d e g6 g4 ≠ 0) :
    2*L a g6*F a b d e g6 g4-12800*d^3 ≠ 0 := by
  obtain ⟨hl,hl',_⟩ := g.constants hf
  obtain ⟨hd,hb,hm⟩ := g.degrees hf
  have hM : M b g4 ≠ 0 := fun z => by rw [z,natDegree_zero] at hm; omega
  have hu := g.d_ne hf
  have hn : derivative b ≠ 0 := by simp [derivative_eq_zero,hb]
  intro ht
  have he := eliminate g hf
  rw [ht,mul_zero,zero_mul] at he
  have he' := (mul_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_right hn)).resolve_left
    (by norm_num)
  have hh : (3*L a g6*d*M b g4).natDegree = 2 := by
    rw [natDegree_mul (mul_ne_zero (mul_ne_zero (by norm_num) hl') hu) hM,
      natDegree_mul (mul_ne_zero (by norm_num) hl') hu,natDegree_mul (by norm_num) hl',
      natDegree_ofNat,hm,hl,hd]
  have hk := g.one
  have hs : (3*L a g6*d*M b g4).natDegree ≤ 0 := by
    rw [show 3*L a g6*d*M b g4 = L a g6*F a b d e g6 g4+6400*d^3 by
      linear_combination -he']
    compute_degree
    omega
  omega

omit [CharZero K] in
theorem constant_eval {t : Polynomial K} (hd : t.natDegree = 0) (ht : t ≠ 0)
    (w : K) : t.eval w ≠ 0 := by
  rw [eq_C_of_natDegree_eq_zero hd] at ht ⊢
  simpa using ht

theorem critical [IsAlgClosed K] (g : Laws h a b c d e g6 g4 g2) (hf : F a b d e g6 g4 ≠ 0) :
    ∃ z : K, (derivative h).eval z = 0 ∧ (derivative a).eval z = 0 ∧
      (derivative b).eval z = 0 ∧ (derivative c).eval z = 0 ∧
      (derivative d).eval z = 0 ∧ (derivative e).eval z = 0 := by
  obtain ⟨hl,hl',ha⟩ := g.constants hf
  obtain ⟨hd,hb,_⟩ := g.degrees hf
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (derivative b)
    (degree_ne_of_natDegree_ne (n := 0) (by rw [natDegree_derivative,hb]; decide))
  change (derivative b).eval z = 0 at hz
  have hL := constant_eval hl hl' z
  have ht : (2*L a g6*F a b d e g6 g4-12800*d^3).natDegree = 0 := by
    have hk := g.one
    apply Nat.eq_zero_of_le_zero
    compute_degree
    omega
  have ht' := constant_eval ht (determinant g hf) z
  have hh : (derivative h).eval z = 0 := by
    have he := congrArg (eval z) (eliminate g hf)
    conv_rhs at he => rw [eval_mul,hz,mul_zero]
    rw [eval_mul,eval_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero hL ht')
  obtain ⟨h₁,h₂,_⟩ := differential g hf
  have he : (derivative e).eval z = 0 := by
    have hx := congrArg (eval z) h₁
    simp only [eval_add,eval_mul,hz,mul_zero,add_zero,eval_zero] at hx
    exact (mul_eq_zero.mp hx).resolve_left hL
  refine ⟨z,hh,by rw [derivative_eq_zero.mpr ha,eval_zero],hz,?_,
    by rw [derivative_eq_zero.mpr hd,eval_zero],he⟩
  have hx := congrArg (eval z) h₂
  simp only [eval_add,eval_sub,eval_mul,hz,hh,he,mul_zero,add_zero,sub_zero,eval_zero] at hx
  exact (mul_eq_zero.mp hx).resolve_left hL

end J2.Octic
