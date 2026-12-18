module

public import J2.Integral364.Collision

/-! # Multiplicity of the difference at a triple root -/

@[expose] public section
noncomputable section
namespace J2.Integral364
open Polynomial
open scoped Classical

open Good IsLocalRing
variable {K : Type*} [Field K] {R : ValuationSubring K} {A B E T W : K[X]}
    {a b c d z u v w J : K} {i j n m : ℕ}
    {F G H U V M : (ResidueField R)[X]} {r s t : ResidueField R}
open GD

theorem simple [CharP K 19] (h : Primitive A B E) (ha : A ≠ 0) (hb : B ≠ 0)
    (ho : A.rootMultiplicity z = 3) (hp : B.rootMultiplicity z = 4) :
    6 ≤ E.rootMultiplicity z := by
  by_contra! hl
  let e := E.rootMultiplicity z
  obtain ⟨F,hF,hf⟩ := order_factor ha z
  obtain ⟨G,hG,_⟩ := order_factor hb z
  obtain ⟨H,hH,hh⟩ := order_factor (h.nonzero hb) z
  rw [ho] at hF
  rw [hp] at hG
  let D := X-C z
  have hu : D*derivative A = D^3*(↑(3:ℕ)*F+D*derivative F) := at_order_derivative hF
  have hv : D*derivative E = D^e*((e:K[X])*H+D*derivative H) := at_order_derivative hH
  have hc : 4*(↑(3:ℕ)*F+D*derivative F)*H-F*((e:K[X])*H+D*derivative H) =
      D^(9-(3+e))*G^2 := by
    apply mul_left_cancel₀ (pow_ne_zero (3+e) (X_sub_C_ne_zero z))
    change D^(3+e)*_ = D^(3+e)*_
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (show 3+e ≤ 9 by unfold e; omega),pow_add]
    have hx : 4*(D*derivative A)*E-A*(D*derivative E) = D*B^2 := by
      linear_combination D*h.first
    rw [hu,hv,hF,hG,hH] at hx
    unfold e D at *
    linear_combination hx
  have he := congrArg (eval z) hc
  have hr : 9-(3+e) ≠ 0 := by unfold e; omega
  simp only [D,eval_sub,eval_mul,eval_add,eval_pow,eval_natCast,eval_ofNat,eval_X,eval_C,
    sub_self,zero_mul,add_zero,zero_pow hr] at he
  have hn : (12:K) ≠ e := by
    intro hx
    have hy : 12 ≡ e [MOD 19] := (CharP.natCast_eq_natCast K 19).mp hx
    unfold Nat.ModEq e at hy
    omega
  apply mul_ne_zero (sub_ne_zero.mpr hn) (mul_ne_zero hf hh)
  linear_combination he

end J2.Integral364
