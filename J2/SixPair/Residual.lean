module

public import J2.SixPair.Period

/-! # The four corrections before the inhomogeneous term of order 29 -/

@[expose] public section
noncomputable section
namespace J2.SixPair
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q H T R U V W : Plane K} {f M : K[X]}
  {J a b z u v w : K} {γ i d k : ℕ}
  {S : Plane K} {g : K[X]} {A : ℤ}

def residual (P Q : Plane K) (a b u v : K) :=
  Q^2-P^3-MvPolynomial.C a*(x K^7*(P*Q))-
    MvPolynomial.C b*(x K^14*P^2)-MvPolynomial.C u*(x K^21*Q)-
      MvPolynomial.C v*(x K^28*P)

theorem bracket (P Q : Plane K) :
    localJac 14 42 P (Q^2-P^3) = MvPolynomial.C (2:K)*Q*localJac 14 21 P Q := by
  have he := localJac_cancel (s := 3) (r := 2) (E := 14) (F := 21) (T := 42)
    (by decide) (by decide) 1 P Q
  norm_num at he
  rwa [mul_assoc]

theorem last_bracket (P : Plane K) : localJac 14 42 P (x K^28*P) = 0 := by
  have ht := localJac_pad (by decide : (14:ℤ) ≤ 42) 14 P P
  rw [show localJac 14 14 P P = 0 by unfold localJac; ring,mul_zero] at ht
  exact ht

theorem small_of_mult (he : localJac 14 42 P R =
    S*localJac 14 21 P Q) (hj : localJac 14 21 P Q = MvPolynomial.C J*x K^29) :
    Small P R := by
  rw [Small,he,hj]
  exact (bound_horizontal S).mul (((bound_x K _).pow 29).C_mul J)

theorem first_small (h : Frame γ P Q R f J) : Small P (x K^7*(P*Q)) := by
  apply small_of_mult (S := x K^7*P) _ h.equation
  have he := localJac_pad (by decide : (14:ℤ)+21 ≤ 42) 14 P (P*Q)
  rw [localJac_mul,show localJac 14 14 P P = 0 by unfold localJac; ring,
    zero_mul,zero_add] at he
  rw [mul_assoc]
  exact he

theorem fourteenth (P : Plane K) : Small P (x K^14*P^2) := by
  have he := localJac_pad (by decide : (2:ℕ)*(14:ℤ) ≤ 42) 14 P (P^2)
  rw [localJac_pow,show localJac 14 14 P P = 0 by unfold localJac; ring,mul_zero,mul_zero] at he
  have ht : localJac 14 42 P (x K^14*P^2) = 0 := he
  rw [Small,ht]
  exact bound_zero _ _

theorem Frame.correct [CharZero K] [IsAlgClosed K] (h : Frame γ P Q R f J) (hz : f.rootMultiplicity 1 = 6) :
    ∃ a b u v : K, x K^29 ∣ residual P Q a b u v := by
  have g := h.base hz
  have q := layer_border h.second (pow_ne_zero _ h.monic.ne_zero) 21
  have hp : Layer 0 1 42 (P^3) 42 (f^6) := by
    rw [show (6:ℕ) = 2*3 from rfl,pow_mul]
    exact g.base.pow 3
  have hq : Layer 0 1 42 (Q^2) 42 (f^6) := by
    rw [show (6:ℕ) = 3*2 from rfl,pow_mul]
    exact q.pow 2
  have ht : Layer 0 1 42 (x K^7*(P*Q)) 35 (f^5) := by
    rw [show (5:ℕ) = 2+3 from rfl,pow_add]
    exact (g.base.mul q).pad (by decide)
  obtain ⟨a,ha,ha'⟩ := g.step (small_of_mult (bracket P Q) h.equation)
    (A := 35) (by decide) (by decide) (hq.drop hp (by decide)) ht (by decide) (first_small h)
  have hm : Layer 0 1 42 (x K^14*P^2) 28 (f^4) := by
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul]
    exact (g.base.pow 2).pad (by decide)
  obtain ⟨b,hb,hb'⟩ := g.step ha (A := 28) (by decide) (by decide) ha' hm
    (by decide) (fourteenth P)
  have hs : Small P (x K^21*Q) :=
    small_of_mult (localJac_pad (by decide : (21:ℤ) ≤ 42) 14 P Q) h.equation
  obtain ⟨u,hu,hu'⟩ := g.step hb (A := 21) (by decide) (by decide) hb'
    (q.pad (by decide)) (by decide) hs
  obtain ⟨v,_,hv⟩ := g.step hu (A := 14) (by decide) (by decide) hu'
    (g.base.pad (by decide)) (by decide) (by
      change Small P (x K^28*P)
      rw [Small,last_bracket]
      exact bound_zero _ _)
  refine ⟨a,b,u,v,x_pow_dvd ?_⟩
  intro d hd
  have := hv d hd
  rw [wt_inward] at this
  omega

end J2.SixPair
