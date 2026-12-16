module

public import J2.TwinFour.Tangent

/-! # The inhomogeneous differential equations of orders sixteen and fifteen -/

@[expose] public section
noncomputable section
namespace J2.TwinFour
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] {P Q H T U V W R A B L M N : Plane K}
    {z w α β a b s t u v c d e l p q r J : K} {f g h F G D : K[X]} {i j k m n : ℕ}

variable [CharZero K] {δ : K}

omit [CharZero K] in
theorem coeff_scale (P : Plane K) (c : K) (i : ℕ) :
    coeffX (MvPolynomial.C c*P) i = C c*coeffX P i := by
  ext j
  rw [coeffX_coeff,coeff_C_mul,coeffX_coeff,entry,MvPolynomial.coeff_C_mul,entry]

omit [CharZero K] in
theorem cube_line (hn : δ ≠ 0) (hf : f ≠ 0)
    (hp : border P = C (δ^18)*f^2) (hq : border Q = C (δ^27)*f^3)
    (hl : coeffX P 1 = C (δ^18)*f*g) (hs : Q^2-P^3 = x K^2*R) :
    2*coeffX Q 1 = 3*C (δ^27)*f^2*g := by
  have he := coeffX_eq (show x K^2 ∣ Q^2-P^3 from ⟨_,hs⟩) (by decide : 1 < 2)
  rw [sq,pow_succ,sq] at he
  simp only [coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero] at he
  norm_num [hp,hq,hl,map_pow] at he ⊢
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 27 (C_ne_zero.mpr hn)) (pow_ne_zero 3 hf))
  linear_combination he

structure Equations (f g F G : K[X]) (c : K) : Prop where
  head : 9*f*derivative F-16*derivative f*F = C c*f^2
  line : 9*f*derivative G-15*derivative f*G+4*g*derivative F-8*derivative g*F = C c*f*g

theorem reduce_source (hn : δ ≠ 0) (hf : f ≠ 0)
    (hp : border P = C (δ^18)*f^2) (hq : border Q = C (δ^27)*f^3)
    (hl : coeffX P 1 = C (δ^18)*f*g) (hs : Q^2-P^3 = x K^2*R)
    (hj : localJac 18 16 P W = MvPolynomial.C (2*(2*J))*Q + x K^2*T) :
    Equations f g (border W) (coeffX W 1) (2*J*δ^9) := by
  have hq' := cube_line hn hf hp hq hl hs
  have hh := fun i (hi : i < 2) =>
    coeffX_eq (show x K^2 ∣ localJac 18 16 P W-MvPolynomial.C (2*(2*J))*Q from
      ⟨T,by rw [hj,add_sub_cancel_left]⟩) hi
  have h₀ := hh 0 (by decide)
  have h₁ := hh 1 (by decide)
  rw [coeff_scale] at h₀ h₁
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_radial] at h₀ h₁
  norm_num [hp,hq,hl,map_mul,map_ofNat,map_pow,derivative_mul,derivative_pow] at h₀ h₁ hq'
  have hv := mul_ne_zero (mul_ne_zero (show (2:K[X]) ≠ 0 by norm_num)
    (pow_ne_zero 18 (C_ne_zero.mpr hn))) hf
  have he : 9*f*derivative (border W)-16*derivative f*border W = 2*C J*C δ^9*f^2 := by
    apply mul_left_cancel₀ hv
    linear_combination h₀
  constructor
  · simpa only [map_mul,map_ofNat,map_pow] using he
  norm_num [map_mul,map_ofNat,map_pow]
  apply mul_left_cancel₀ hv
  linear_combination h₁ - C δ^18*g*he + 2*C J*hq'

omit [CharZero K] in
theorem columns (d : Face 2 3 18 5 18 P Q f J)
    (hz : f.rootMultiplicity z = 9) (hw : f.rootMultiplicity w = 9) (hn : z ≠ w)
    (h : Site (frame z l P) (frame z l Q) a t) :
    border (focus 3 2 18 (frame z l P)) = C ((z-w)^18)*parent a^2 ∧
    border (focus 3 2 27 (frame z l Q)) = C ((z-w)^27)*parent a^3 := by
  have ht := pair_roots d.monic d.degree hz hw hn
  rw [h.first,h.second,frame,frame,border_shear _ (by decide),border_shear _ (by decide),
    centered_top d.first ht,centered_top d.second ht,eval_pow,eval_sub,eval_X,eval_C,
    ← pow_mul,← pow_mul]
  exact ⟨rfl,rfl⟩

theorem Transport.equations (d : Face 2 3 18 5 18 P Q f J)
    (hz : f.rootMultiplicity z = 9) (hw : f.rootMultiplicity w = 9) (hn : z ≠ w)
    (h : Site (frame z l P) (frame z l Q) a t)
    (ht : Transport (frame z l P) (frame z l Q) W J)
    (he : entry (frame z l P) 2 17 = (z-w)^18*u) :
    Equations (parent a) (tangent a t u) (border (focus 3 2 16 W))
      (coeffX (focus 3 2 16 W) 1) (2*J*(z-w)^9) := by
  obtain ⟨hp,hq⟩ := columns d hz hw hn h
  have hl := first_tangent h.an h.hp hp (next_degree (m := 17) h.tie.first)
    ((next_coeff (m := 17) h.tie.first).trans he)
  obtain ⟨_,hs⟩ := ht.square
  obtain ⟨_,hj⟩ := ht.bracket
  exact reduce_source (sub_ne_zero.mpr hn) (parent_degree a).1.ne_zero hp hq hl hs hj

end J2.TwinFour
