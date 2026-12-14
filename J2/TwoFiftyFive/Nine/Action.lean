module

public import J2.TwoFiftyFive.Nine.Resonance

/-! # First variations of the polynomial pair and of its quotient -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Nine
open Polynomial

variable {K : Type*} [Field K] {P Q W : Plane K} {J B L : K}
    {g l p q H Z : Polynomial K} {i j n : ℕ}
variable {b c v z t : K} {u r : Polynomial K}

/-- Action on a coefficient of weight m. -/
def act (m : ℕ) (b v z t : K) (f : Polynomial K) :=
  (m:Polynomial K)*(C b+6*C v+C t*X)*f-(C v+C z*X)*GD.radial f

theorem Layers.left [CharZero K] (h : Layers B L g l p q)
    (hw : wedge g l p q = -C L*X^22*(C v+C z*X))
    (hb : B*(4*b+7*v) = 6) (ht : 2*t = 9*z) :
    p = act 2 b v z t g := by
  have hj := h.equation
  rw [hw,h.initial] at hj
  norm_num [GD.radial,derivative_mul,derivative_pow,map_ofNat] at hj
  have h₁ := congrArg (C : K →+* Polynomial K) hb
  have h₂ := congrArg (C : K →+* Polynomial K) ht
  simp only [map_mul,map_add,map_ofNat] at h₁ h₂
  have hn : 2*C B*C L*X^22 ≠ 0 := by
    have := h.nz
    have := h.source
    simp [*]
  apply mul_left_cancel₀ hn
  rw [act,Nat.cast_ofNat,GD.radial]
  linear_combination hj-C L*X^22*g*h₁-2*C B*C L*X^23*g*h₂

theorem Layers.right [CharZero K] (h : Layers B L g l p q)
    (hw : wedge g l p q = -C L*X^22*(C v+C z*X))
    (hp : p = act 2 b v z t g) :
    q = act 3 b v z t l := by
  have hn : g ≠ 0 := fun hz => h.unit (by rw [hz,coeff_zero])
  have he := h.initial
  rw [hp,wedge,act,Nat.cast_ofNat,GD.radial] at hw
  rw [bracket] at he
  apply mul_left_cancel₀ (show 2*g ≠ 0 by simp [hn])
  rw [act,Nat.cast_ofNat,GD.radial]
  linear_combination hw+X*(C v+C z*X)*he

theorem Layers.parameters [CharZero K] (h : Layers B L g l p q) :
    ∃ b v z t c : K, B*(4*b+7*v) = 6 ∧ 2*t = 9*z ∧
      p = act 2 b v z t g ∧ trim g q c = act 3 b v z t l := by
  obtain ⟨c,v,z,hw⟩ := h.linear
  let b := (6/B-7*v)/4
  have hb : B*(4*b+7*v) = 6 := by
    have := h.nz
    unfold b
    field_simp
    ring
  have ht : 2*(9*z/2) = 9*z := by ring
  have hp := (h.trim_law c).left hw hb ht
  exact ⟨_,_,_,_,_,hb,ht,hp,(h.trim_law c).right hw hp⟩

theorem act_divisible (hd : X^n ∣ g) (m : ℕ) (b v z t : K) :
    X^n ∣ act m b v z t g :=
  dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right (GD.radial_dvd hd) _)

theorem quotient_action (hg : g.coeff 0 ≠ 0) (h₀ : X^10 ∣ l-g*u)
    (h₁ : X^10 ∣ q-(p*u+g*r))
    (hp : p = act 2 b v z t g) (hq : trim g q c = act 3 b v z t l) :
    X^10 ∣ r-C c*X^5-act 1 b v z t u := by
  have ht := act_divisible h₀ 3 b v z t
  apply (GD.xpow_cancel (by rwa [← coeff_zero_eq_eval_zero] : g.eval 0 ≠ 0)).mp
  have he : g*(r-C c*X^5-act 1 b v z t u) = act 3 b v z t (l-g*u)-(q-(p*u+g*r)) := by
    rw [hp]
    norm_num [trim,act,GD.radial,derivative_mul] at hq ⊢
    linear_combination hq
  rw [he]
  exact dvd_sub ht h₁

end J2.TwoFiftyFive.Nine
