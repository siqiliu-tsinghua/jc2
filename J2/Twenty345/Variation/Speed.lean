module

public import J2.Twenty345.Variation.Primitive

/-! # Position and amplitude changes in terms of one global primitive -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Variation
open Polynomial GD Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J u v a b c z : K} {f A B F G L H p : K[X]}
    {T : ℕ → Plane K} {s : Finset K} {m : K → ℕ}
open Poles Minors

omit [IsAlgClosed K] in
private theorem calculate (ha : A.eval 0 ≠ 0)
    (hp : 5*p = 2*(X^3*A)*(5*(X^3*A)*derivative B-3*derivative (X^3*A)*B))
    (ht : X^6 ∣ p+derivative ((X^3*A)^2)*C u)
    (hs : 3*(p+derivative ((X^3*A)^2)*C u).coeff 6 =
      -16*c*((X^3*A)^2).coeff 6) :
    5*u = 3*B.eval 0 ∧ 10*c = 3*(derivative B).eval 0 := by
  let H := 10*X*A^2*derivative B+2*A*(3*A+X*derivative A)*(5*C u-3*B)
  have he : (5:K[X])*(p+derivative ((X^3*A)^2)*C u) = X^5*H := by
    unfold H
    norm_num [derivative_mul,derivative_pow,map_ofNat] at hp ⊢
    linear_combination hp
  have h₀ := congrArg (fun r : K[X] => r.coeff 5) he
  rw [coeff_ofNat_mul,X_pow_dvd_iff.mp ht 5 (by decide),show (5:ℕ) = 0+5 by decide,
    coeff_X_pow_mul,coeff_zero_eq_eval_zero] at h₀
  norm_num [H] at h₀
  have hu : 5*u = 3*B.eval 0 := by
    exact sub_eq_zero.mp (h₀.resolve_left ha)
  refine ⟨hu,?_⟩
  have h₁ := congrArg (fun r : K[X] => r.coeff 6) he
  have hc : (derivative H).eval 0 = H.coeff 1 := by
    rw [← coeff_zero_eq_eval_zero,coeff_derivative];simp
  rw [coeff_ofNat_mul,show (6:ℕ) = 1+5 by decide,coeff_X_pow_mul,← hc] at h₁
  have ha' : ((X^3*A)^2).coeff 6 = A.eval 0^2 := by
    rw [mul_pow,← pow_mul,show (6:ℕ) = 0+3*2 by decide,coeff_X_pow_mul,coeff_zero_eq_eval_zero,eval_pow]
  rw [ha'] at hs
  norm_num [H,derivative_mul,derivative_pow,map_ofNat,hu] at h₁ hs
  apply mul_left_cancel₀ (pow_ne_zero 2 ha)
  linear_combination 5*hs/8 - 3*h₁/8

omit [IsAlgClosed K] in
theorem Local.speed {w : K} (g : Local P Q z w u c)
    (h : Input P Q R f J) (hz : f.rootMultiplicity z = 3)
    (hp : 5*coeffX P 1 = 2*f*(5*f*derivative B-3*derivative f*B)) :
    5*u = 3*B.eval z ∧ 10*c = 3*(derivative B).eval z := by
  obtain ⟨F,hf,hF⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hf
  have hh : f.comp (X+C z) = X^3*F.comp (X+C z) := by
    rw [hf,mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right]
  have hb : border (center z P) = (X^3*F.comp (X+C z))^2 := by
    rw [border_center,h.first,pow_comp,hh]
  have hx : 5*coeffX (center z P) 1 = 2*(X^3*F.comp (X+C z))*
      (5*(X^3*F.comp (X+C z))*derivative (B.comp (X+C z))-
        3*derivative (X^3*F.comp (X+C z))*B.comp (X+C z)) := by
    rw [center_first,← hh]
    have he := congrArg (compRingHom (X+C z)) hp
    simp only [map_mul,map_ofNat,map_sub] at he
    simpa [derivative_comp] using he
  have hs := g.scale
  have ht := g.tangent
  rw [hb] at hs ht
  simpa [derivative_comp] using calculate (by simpa using hF) hx ht hs

end J2.Twenty345.Variation
