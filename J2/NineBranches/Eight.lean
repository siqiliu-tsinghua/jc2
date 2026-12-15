module

public import J2.NineBranches.Remainder

/-! # The eight conjugate values cannot cancel the contribution at zero -/

@[expose] public section
noncomputable section
namespace J2.NineBranches
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] {P Q : Plane K} {f A B T S R : K[X]} {J z b : K}

theorem point (h : f^2 ∣ 32*derivative f*A^2-12*f*A*derivative A-3*C J)
    (hj : J ≠ 0) (hz : f.eval z = 0) :
    32*(derivative f).eval z*(A.eval z)^2 = 3*J ∧
    32*(derivative (derivative f)).eval z*A.eval z +
      52*(derivative f).eval z*(derivative A).eval z = 0 := by
  obtain ⟨T,hT⟩ := h
  have h₁ := congrArg (eval z) hT
  norm_num [hz] at h₁
  have h' : 32*(derivative f).eval z*(A.eval z)^2 = 3*J := by linear_combination h₁
  have ha : A.eval z ≠ 0 := by
    intro hn
    rw [hn,zero_pow (by decide),mul_zero] at h'
    exact mul_ne_zero (by norm_num) hj h'.symm
  refine ⟨h',?_⟩
  have h₂ := congrArg derivative hT
  norm_num [derivative_pow,derivative_mul,map_ofNat] at h₂
  have hh := congrArg (eval z) h₂
  norm_num [hz] at hh
  apply mul_left_cancel₀ ha
  linear_combination hh

theorem fixed_point {a c : K} (hb : b ≠ 0) (hz : z^8 = b) (hj : J ≠ 0)
    (he : -32*b*a^2 = 3*J) (hs : 256*b*(c*b+a)^2 = 3*J)
    (hd : 32*(72*z^7)*(c*b+a) + 52*(8*b)*(c*8*z^7) = 0) : False := by
  have h₁ : 13*a = 22*(c*b+a) := by
    apply mul_left_cancel₀ (show -256*b ≠ 0 by exact mul_ne_zero (by norm_num) hb)
    linear_combination z*hd - (2304*a+5632*b*c)*hz
  have h₂ : 1836*3*J = 0 := by
    linear_combination -1352*he-484*hs - 256*b*(13*a+22*(c*b+a))*h₁
  exact mul_ne_zero (by norm_num) hj h₂

theorem eight [IsAlgClosed K] (h : Face 3 4 3 19 9 P Q f J)
    (hz : f.rootMultiplicity 0 = 1) (hf : f = X*(X^8-C b)) (hb : b ≠ 0)
    (hg : Grid P 13 8 (-351)) (hv : AtIndex P (y K*Q) 27 128 1 0) : False := by
  obtain ⟨hq,ht⟩ := rows h hz
  obtain ⟨S,hd,hs⟩ := short h hf hq hv
  obtain ⟨a,c,hS⟩ := reduce hg hd hs
  obtain ⟨T,hT⟩ := hs
  obtain ⟨z,hz'⟩ := IsAlgClosed.exists_pow_nat_eq b (by decide : 0 < 8)
  have h₁ := (point ht h.jn (z := 0) (by simp [hf])).1
  obtain ⟨h₂,h₃⟩ := point ht h.jn (z := z) (by simp [hf,hz'])
  have he : f = X^9-C b*X := by rw [hf]; ring
  rw [sub_eq_iff_eq_add,hS] at hT
  norm_num [he,hT,derivative_mul,derivative_pow,map_ofNat,hz'] at h₁ h₂ h₃
  apply fixed_point (a := a) (c := c) hb hz' h.jn
  · linear_combination h₁
  · linear_combination h₂
  · linear_combination h₃

end J2.NineBranches
