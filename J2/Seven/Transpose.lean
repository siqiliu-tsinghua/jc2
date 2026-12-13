module

public import J2.Seven.Cap

/-!
# Turning the sevenfold root into a simple border

Substitute X Y² for X, then remove Y¹⁴ and Y²¹. The resulting equation
uses two Euler derivatives. Both annihilate X⁴Y in weight four.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Seven

variable {K : Type*} [Field K] {P Q A B R : Plane K} {f : Polynomial K} {α J : K}
  {a : ℤ} {m : ℕ}

def pull : Plane K →ₐ[K] Plane K := subst (x K*y K^2) (y K)

theorem border_pull (P : Plane K) : border (pull P) = border P := by
  conv_lhs => rw [P.as_sum,map_sum,map_sum]
  conv_rhs => rw [P.as_sum,map_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp [monomial_pair,pull]

theorem turn (h : Bound (inward 1 2) P (-(m:ℤ))) (hp : Bound (axis 0) P a)
    (hb : border P = Polynomial.X^m*f) :
    ∃ A, pull P = y K^m*A ∧ Bound (axis 0) A a ∧ border A = f := by
  let term (d : Exponent) := C (P.coeff d)*(x K^d 0*y K^(2*d 0+d 1-m))
  let A := ∑ d ∈ P.support, term d
  have he : pull P = y K^m*A := by
    conv_lhs => rw [P.as_sum,map_sum]
    unfold A
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hw := h d hd
    rw [wt_inward] at hw
    have hh : y K^(2*d 0+d 1) = y K^m*y K^(2*d 0+d 1-m) := by
      rw [← pow_add,Nat.add_sub_cancel' (by omega)]
    simp only [term,pull,monomial_pair,map_mul,map_pow,subst_C,subst_x,subst_y,
      mul_pow,← pow_mul]
    rw [pow_add] at hh
    linear_combination C (P.coeff d)*x K^d 0*hh
  refine ⟨A,he,bound_sum ?_,?_⟩
  · intro d hd
    have hw := hp d hd
    rw [wt_axis] at hw
    apply Bound.C_mul
    apply (((bound_x K (axis 0)).pow _).mul ((bound_y K (axis 0)).pow _)).mono
    simpa [axis] using hw
  · have hh := congrArg border he
    rw [border_pull,hb,map_mul,map_pow,border_y] at hh
    exact mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) hh.symm

def twist (E : ℤ) (P : Plane K) := 4*y K*pderiv 1 P-(E:Plane K)*P

def br (E F : ℤ) (P Q : Plane K) :=
  radial E P * twist F Q - twist E P * radial F Q

theorem change (P Q : Plane K) :
    y K*pull (localJac 8 12 P Q) =
      radial 8 (pull P)*(y K*pderiv 1 (pull Q)-24*pull Q) -
        (y K*pderiv 1 (pull P)-16*pull P)*radial 12 (pull Q) := by
  simp only [localJac,radial,pull,map_sub,map_mul,pderiv_subst,subst_x,map_intCast]
  norm_num [x,y,pderiv_pow]
  ring

theorem source (he : localJac 8 12 P Q = C J*x K^17)
    (ha : pull P = y K^14*A) (hb : pull Q = y K^21*B) :
    br 8 12 A B = C (4*J)*x K^17 := by
  have ht := change P Q
  rw [ha,hb,he,map_mul,map_pow] at ht
  unfold pull at ht
  rw [subst_x,subst_C] at ht
  unfold br twist
  norm_num [radial,x,y,pderiv_pow,map_ofNat] at ht ⊢
  apply mul_left_cancel₀ (pow_ne_zero 35 (X_ne_zero (1:Fin 2) : y K ≠ 0))
  linear_combination -4*ht

abbrev lin (c : K) := Polynomial.X-Polynomial.C c

structure Frame (P Q : Plane K) (α J : K) : Prop where
  an : α ≠ 0
  jn : J ≠ 0
  hp : Bound (axis 0) P 8
  hq : Bound (axis 0) Q 12
  first : border P = (lin α)^2
  second : border Q = (lin α)^3
  equation : br 8 12 P Q = C (4*J)*x K^17

theorem frame_of [CharZero K] [IsAlgClosed K] {U V : Plane K}
    (hs : Double.Column 4 3 8 7 U V f J) (hp : Bound (axis 0) U 8) (hq : Bound (axis 0) V 12) :
    ∃ A B α, Frame A B α J := by
  obtain ⟨α,ha,hf⟩ := shape hs
  have ht := HundredEight.seven hs
  obtain ⟨A,h₁,h₂,h₃⟩ := turn (m := 14) (by simpa using ht.first) hp
    (f := (lin α)^2) (by rw [hs.first,hf,mul_pow,← pow_mul])
  obtain ⟨B,h₄,h₅,h₆⟩ := turn (m := 21) (by simpa using ht.second) hq
    (f := (lin α)^3) (by rw [hs.second,hf,mul_pow,← pow_mul])
  exact ⟨A,B,α,ha,hs.jn,h₂,h₅,h₃,h₆,source hs.equation h₁ h₄⟩

theorem frame [CharZero K] [IsAlgClosed K] (h : Double.Strip 4 3 8 7 5 P Q R f J) :
    ∃ A B α, Frame A B α J := by
  obtain ⟨U,V,S,hs,hp,hq⟩ := cap h
  exact frame_of hs.toColumn hp hq

end J2.Seven
