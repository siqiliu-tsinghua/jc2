module

public import J2.FourSix.Spectrum
public import J2.Seven.Shape

/-! # Clearing the two finite quotients and retaining the degree-two correction -/

@[expose] public section
noncomputable section
namespace J2.FourSix
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q U V T R : Plane K} {z b J : K} {f g : Polynomial K}
  {m n q : ℕ}
  {D E L : Plane K} {d : K}

def base (T R : Plane K) := 8*T^3 + 12*(x K^34*(T*R))

variable [CharZero K]

theorem third (hq : border Q = f^3) (ht : border T = f) (hf : f ≠ 0)
    (hp : P = T^2+x K^34*R)
    (he : Q^2-P^3 = x K^104*(C d*P)+x K^117*E) :
    x K^68 ∣ 8*Q-base T R := by
  have hn : border (8*Q+base T R) ≠ 0 := by
    have hb : border (8*Q+base T R) = 16*f^3 := by
      simp only [base,map_add,map_mul,map_pow,map_ofNat,border_x,hq,ht]
      ring
    rw [hb]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hf)
  apply x_pow_cancel hn
  refine ⟨64*(x K^36*(C d*P)+x K^49*E)+48*T^2*R^2+64*x K^34*R^3,?_⟩
  rw [hp] at he ⊢
  unfold base
  linear_combination 64*he

omit [CharZero K] in
theorem identity (hp : P = T^2+x K^34*R) (hu : 8*Q-base T R = x K^68*U)
    (he : Q^2-P^3 = x K^104*(C d*P)+x K^117*E) :
    16*P*(T*U-3*R^2-4*(x K^36*C d)) =
      x K^34*(64*x K^15*E-8*R*T*U+16*R^3-x K^34*U^2) := by
  apply mul_left_cancel₀ (pow_ne_zero 68 (show x K ≠ 0 from X_ne_zero _))
  unfold base at hu
  rw [hp] at he ⊢
  linear_combination 64*he - (8*Q+(8*T^3+12*(x K^34*(T*R)))+x K^68*U)*hu

/-- Scaled versions of the finite auxiliary polynomials in §5.1.
    Subtract the scalar term from the quadratic at the outset. -/
structure Reduction (P E R D L : Plane K) : Prop where
  nz : border R ≠ 0
  deg : Level (dir 1 1) D 2
  eqn : 16*P*D+8*R^3+x K^34*L = 64*x K^15*E

theorem reduce (h : Frame P Q f b J) (hp : P = T^2+x K^34*R)
    (ht : border T = f) (hr : border R ≠ 0)
    (hT : Level (dir 1 1) T 26) (hR : Level (dir 1 1) R 18)
    (he : Q^2-P^3 = x K^104*(C d*P)+x K^117*E) :
    ∃ D L, Reduction P E R D L := by
  obtain ⟨U,hu⟩ := third h.face.second ht h.face.monic.ne_zero hp he
  have hb : Level (dir 1 1) (base T R) 78 :=
    ((hT.pow 3).nat_mul 8).add ((((bound_x _ _).pow 34).mul (hT.mul hR)).nat_mul 12)
  have hU : Level (dir 1 1) U 10 := by
    have : Level (dir 1 1) (8*Q-base T R) 78 := (h.second.nat_mul 8).sub hb
    rw [hu] at this
    exact strip this rfl
  have hi := identity hp hu he
  have hn : border (16*P) ≠ 0 := by
    rw [map_mul,map_ofNat,h.face.first]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ h.face.monic.ne_zero)
  obtain ⟨D,hD⟩ := x_pow_cancel hn (show x K^34 ∣ _ from ⟨_,hi⟩)
  refine ⟨D,8*R*(D+4*x K^2*C d)+U^2,hr,?_,?_⟩
  · have hv : Level (dir 1 1) (T*U-3*R^2-4*(x K^36*C d)) 36 :=
      ((hT.mul hU).sub ((hR.pow 2).nat_mul 3)).sub
        ((((bound_x _ _).pow _).mul (bound_C _ _)).nat_mul 4)
    rw [hD] at hv
    exact strip hv rfl
  rw [hD,mul_left_comm] at hi
  have hw := mul_left_cancel₀ (pow_ne_zero 34 (show x K ≠ 0 from X_ne_zero _)) hi
  linear_combination hw-8*R*hD

end J2.FourSix
