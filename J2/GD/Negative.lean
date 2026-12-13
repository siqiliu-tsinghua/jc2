module

public import J2.Local.Eliminate
public import J2.Lower.Exact

/-!
# Negative Gelfand–Dickey clock

For μ = m/n the unknown rational function R = N/D satisfies
n R' + m (f'/f) R = c. All equalities here are polynomial identities.
The character at zero records the congruence inherited from the chart.
-/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.GD

variable {K : Type*} [Field K] {f g N D U V : Polynomial K}
  {m n r : ℕ} {c z : K} {p k : ℤ}

structure Negative (m n : ℕ) (f N D : Polynomial K) (c : K) : Prop where
  pos : 0 < m
  den : 0 < n
  nz : f ≠ 0
  source : c ≠ 0
  denom : D ≠ 0
  eqn : n*f*(derivative N*D-N*derivative D) + m*derivative f*N*D = C c*f*D^2

def Character (p k : ℤ) (N D : Polynomial K) : Prop :=
  p ∣ k*((N.rootMultiplicity 0:ℤ)-D.rootMultiplicity 0-1)

theorem Character.mul (h : Character p k (g*N) (g*D)) (hn : g*N ≠ 0) (hd : g*D ≠ 0) :
    Character p k N D := by
  unfold Character at *
  rwa [rootMultiplicity_mul hn,rootMultiplicity_mul hd,Nat.cast_add,Nat.cast_add,
    add_sub_add_left_eq_sub] at h

namespace Negative

theorem nonzero (h : Negative m n f N D c) : N ≠ 0 := by
  intro he
  have h₁ := h.eqn
  simp only [he,map_zero,zero_mul,mul_zero,sub_zero,add_zero] at h₁
  exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr h.source) h.nz) (pow_ne_zero _ h.denom) h₁.symm

theorem cancel (h : Negative m n f (g*N) (g*D) c) :
    Negative m n f N D c := by
  refine ⟨h.pos,h.den,h.nz,h.source,right_ne_zero_of_mul h.denom,?_⟩
  have he := h.eqn
  rw [derivative_mul,derivative_mul] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 (left_ne_zero_of_mul h.denom))
  linear_combination he

theorem mul (h : Negative m n f N D c) (hg : g ≠ 0) :
    Negative m n f (g*N) (g*D) c := by
  refine ⟨h.pos,h.den,h.nz,h.source,mul_ne_zero hg h.denom,?_⟩
  rw [derivative_mul,derivative_mul]
  linear_combination g^2*h.eqn

theorem reduce (h : Negative m n f N D c) :
    ∃ U V g : Polynomial K, N = g*U ∧ D = g*V ∧ IsRelPrime U V ∧ Negative m n f U V c := by
  obtain ⟨U,V,g,hr,rfl,rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors N h.nonzero D
  exact ⟨U,V,g,rfl,rfl,hr,h.cancel⟩

theorem of_stop {A B E : ℤ} (hf : f ≠ 0) (hd : D ≠ 0)
    (ha : 0 < A) (he : E < 0) (hc : c ≠ 0)
    (hr : RowRel A (A+B-E) f D)
    (hstop : (A:Polynomial K)*f*derivative g - (B:Polynomial K)*g*derivative f = C c*D) :
    Negative (-E).toNat A.toNat f (f*g) D c := by
  refine ⟨by omega,by omega,hf,hc,hd,?_⟩
  rw [show (A.toNat:Polynomial K) = (A:Polynomial K) by
        rw [← Int.cast_natCast,Int.toNat_of_nonneg ha.le],
      show ((-E).toNat:Polynomial K) = -(E:Polynomial K) by
        rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_neg],derivative_mul]
  unfold RowRel at hr
  rw [Int.cast_sub,Int.cast_add] at hr
  linear_combination f*D*hstop - f*g*hr

variable [CharZero K]

theorem of_power {α : K} (h : Negative m (r*n) (C α * f^r) N D c)
    (hr : 0 < r) (hn : 0 < n) (hf : f ≠ 0) : Negative m n f N D (c/r) := by
  have hr' : (r:K) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  refine ⟨h.pos,hn,hf,div_ne_zero h.source hr',h.denom,?_⟩
  have hh := h.eqn
  rw [derivative_mul,derivative_C,zero_mul,zero_add,Nat.cast_mul] at hh
  have hz : (r:Polynomial K)*C (c/r) = C c := by
    rw [← map_natCast (C : K →+* Polynomial K),← map_mul,mul_div_cancel₀ c hr']
  apply mul_left_cancel₀ (mul_ne_zero h.nz (Nat.cast_ne_zero.mpr hr.ne' : (r:Polynomial K) ≠ 0))
  linear_combination f*hh - (m:Polynomial K)*N*D*C α*scaled_derivative_pow f r -
    C α*f^r*f*D^2*hz

end Negative
end J2.GD
