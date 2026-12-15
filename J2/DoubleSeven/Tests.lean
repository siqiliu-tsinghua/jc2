module

public import J2.DoubleSeven.Product
public import J2.DoubleSeven.Equations
public import J2.DoubleSeven.Square
public import J2.DoubleSeven.Higher

/-! # Five additional scalar consequences of the exterior cubic -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial

variable {K : Type*} [Field K] {F G H : K[X]}
    {c d h u v w r s l t R S U V q : K}
open TwoTwentyEight
variable {a j r' s' e : K} {p : K[X]} {i m n : ℕ}
    {P Q Z W : Plane K} {J α : K} {f : K[X]}

namespace Extra

theorem translate {j : ℕ} (b : K) (hx : ∀ i ≤ n, rho j (X^i*p) = 0) :
    rho j (delta b^n*p) = 0 := by
  induction n generalizing p with
  | zero => simpa using hx 0 le_rfl
  | succ n ih =>
    rw [pow_succ,mul_assoc]
    apply ih
    intro i hi
    rw [show X^i*(delta b*p) = X^(i+1)*p+C (b-1)*(X^i*p) by
          rw [delta,map_sub,map_one]; ring,map_add,rho_C,hx _ (by omega),hx _ (by omega)]
    ring

variable [CharZero K] [IsAlgClosed K] (k : Pair P Q W f J a c (cubic c u v w))
    (z : Clearing P Q Z) (o : Rows Z α F G H)
    (g : Pattern F G H a c d h R U l S V q t)
include k z o

theorem test₂ (hi : i ≤ 2) :
    rho 5 (delta c^i*cubic c u v w*line₂ a c F G 3) = 0 := by
  rw [mul_assoc]
  apply translate
  intro j hj
  rw [← mul_assoc,← pow_one (cubic c u v w)]
  exact k.line₂_zero z o (by omega) (by decide)

theorem test₃ (hi : i ≤ 4) :
    rho 7 (delta c^i*cubic c u v w*line₃ a c F G H 4) = 0 := by
  rw [mul_assoc]
  apply translate
  intro j hj
  rw [← mul_assoc,← pow_one (cubic c u v w)]
  exact k.line₃_zero z o (by omega) (by decide)

include g

theorem first_eq : e110 c d h u w = 0 := by
  have h₀ := k.line₁_zero (i := 0) (m := 2) (n := 1) z o (by decide) (by decide)
  rw [pow_zero,one_mul,pow_one,g.factor₁,rho_C,map_sub,rho_shift _ 2 1,e110_eq] at h₀
  exact (mul_eq_zero.mp h₀).resolve_left k.slope_ne

theorem second_eq : e211 c d h u v l = 0 := by
  have h₀ := test₂ k z o (i := 1) (by decide)
  rw [pow_one,g.factor₂,rho_C,map_add,map_sub,rho_shift _ 2 3,rho_shift _ 4 1,e211_eq] at h₀
  exact (mul_eq_zero.mp h₀).resolve_left (pow_ne_zero _ k.slope_ne)

theorem next_eq : e212 c d h u v w R U l = 0 := by
  have h₀ := test₂ k z o (i := 2) (by decide)
  rw [g.factor₂,rho_C,map_add,map_sub,rho_shift _ 2 3,rho_shift _ 4 1,e212_eq] at h₀
  exact (mul_eq_zero.mp h₀).resolve_left (pow_ne_zero _ k.slope_ne)

theorem square_eq : e220 c d h u v w R U l = 0 := by
  have h₀ := k.line₂_zero (i := 0) (m := 4) (n := 2) z o (by decide) (by decide)
  rw [pow_zero,one_mul,g.square,rho_C,map_add,map_sub,rho_shift _ 2 3,rho_shift _ 4 1,
    ← map_ofNat (C : K →+* K[X]) 2,rho_C,← map_ofNat (C : K →+* K[X]) 3,rho_C,e220_eq] at h₀
  exact (mul_eq_zero.mp h₀).resolve_left (pow_ne_zero _ k.slope_ne)

theorem third_eq : e313 c d h u v w R U l t = 0 := by
  have h₀ := test₃ k z o (i := 3) (by decide)
  rw [g.factor₃,rho_C,map_sub,map_add,map_sub,rho_shift _ 2 5,rho_shift _ 4 3,rho_shift _ 6 1,
    e313_eq] at h₀
  exact (mul_eq_zero.mp h₀).resolve_left (pow_ne_zero _ k.slope_ne)

end Extra

end J2.DoubleSeven
