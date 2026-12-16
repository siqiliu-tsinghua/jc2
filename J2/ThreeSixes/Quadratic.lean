module

public import J2.ThreeSixes.Corrections
public import J2.Seven.Shape

/-! # A residual of width one after the square and cubic corrections -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixes
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q U V T R : Plane K} {z a b j J : K} {f g : Polynomial K}
  {m n q : ℕ}
  {D E L : Plane K} {d : K}

def base (T R : Plane K) := 8*T^3 + 12*(x K^13*(T*R))

variable [CharZero K]

theorem third (hq : border Q = f^3) (ht : border T = f) (hf : f ≠ 0)
    (hp : P = T^2+x K^13*R)
    (he : Q^2-P^3 = x K^40*(C d*P)+x K^45*E) :
    x K^26 ∣ 8*Q-base T R := by
  have hn : border (8*Q+base T R) ≠ 0 := by
    have hb : border (8*Q+base T R) = 16*f^3 := by
      simp only [base,map_add,map_mul,map_pow,map_ofNat,border_x,hq,ht]
      ring
    rw [hb]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hf)
  apply x_pow_cancel hn
  refine ⟨64*(x K^14*(C d*P)+x K^19*E)+48*T^2*R^2+64*x K^13*R^3,?_⟩
  rw [hp] at he ⊢
  unfold base
  linear_combination 64*he

omit [CharZero K] in
theorem identity (hp : P = T^2+x K^13*R) (hu : 8*Q-base T R = x K^26*U)
    (he : Q^2-P^3 = x K^40*(C d*P)+x K^45*E) :
    16*P*(T*U-3*R^2-4*(x K^14*C d)) =
      x K^13*(64*x K^6*E-8*R*T*U+16*R^3-x K^13*U^2) := by
  apply mul_left_cancel₀ (pow_ne_zero 26 (show x K ≠ 0 from X_ne_zero _))
  unfold base at hu
  rw [hp] at he ⊢
  linear_combination 64*he - (8*Q+(8*T^3+12*(x K^13*(T*R)))+x K^26*U)*hu

omit [CharZero K] in
theorem multiple (h : Rim m P d) (k : ℕ) : Rim m ((k:Plane K)*P) d := by
  simpa using h.C_mul (k:K)

structure Reduction (P E R D L : Plane K) (d : K) : Prop where
  nz : border R ≠ 0
  light : 2 ≤ (border R).rootMultiplicity 0
  deg : Rim 1 D d
  eqn : 16*P*D+8*R^3+x K^13*L = 64*x K^6*E

theorem reduce [IsAlgClosed K] (h : Frame P Q f J z a b)
    (he : Q^2-P^3 = x K^40*(C d*P)+x K^45*E) :
    ∃ R D L, Reduction P E R D L b := by
  obtain ⟨T,R,hp,ht,hT,hR,hr,hl⟩ := h.square
  obtain ⟨U,hu⟩ := third h.face.second ht h.face.monic.ne_zero hp he
  have hb : Rim 30 (base T R) b :=
    (multiple (hT.power 3) 8).add (multiple ((Rim.x_power 13 b).mul (hT.mul hR)) 12)
  have hU : Rim 4 U b := by
    have hh : Rim 30 (8*Q-base T R) b := (multiple h.right 8).sub hb
    rw [hu] at hh
    exact DoubleRim.unpad hh rfl
  have hi := identity hp hu he
  have hn : border (16*P) ≠ 0 := by
    rw [map_mul,map_ofNat,h.face.first]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ h.face.monic.ne_zero)
  obtain ⟨D,hD⟩ := x_pow_cancel hn (show x K^13 ∣ _ from ⟨_,hi⟩)
  refine ⟨R,D,8*R*(D+4*x K*C d)+U^2,hr,hl,?_,?_⟩
  · have hv : Rim 14 (T*U-3*R^2-4*(x K^14*C d)) b :=
      ((hT.mul hU).sub (multiple (hR.power 2) 3)).sub
        (multiple (by rw [mul_comm]; exact (Rim.x_power 14 b).C_mul d) 4)
    rw [hD] at hv
    exact DoubleRim.unpad hv rfl
  rw [hD,mul_left_comm] at hi
  have hw := mul_left_cancel₀ (pow_ne_zero 13 (show x K ≠ 0 from X_ne_zero _)) hi
  linear_combination hw-8*R*hD

end J2.ThreeSixes
