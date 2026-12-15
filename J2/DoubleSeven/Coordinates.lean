module

public import J2.DoubleSeven.System

/-! # Recovering the normalized rows from the quartic center -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles
open Residue hiding line

variable {K : Type*} [Field K] {N A F G H : K[X]} {ε z d b a u w m J : K}
    {n R S α β γ t v l r : K} {P Q Z : Plane K}

open TwoTwentyEight

structure Coords (N A : K[X]) (b z ε m d R S n α β γ : K) : Prop where
  base : N.eval z = m
  slope : (derivative N).eval z = ε*m*n
  flat : (derivative (derivative N)).eval z = 0
  value : A.eval z = d*α
  first : (derivative A).eval z = ε*d*β
  second : (derivative (derivative A)).eval z = d*γ
  offset : b = m*d*(R-α)
  rel : S = 2*R*α-α^2

theorem Coords.reading (h : Coords N A b z ε m d R S n α β γ) (he : ε*ε = 1)
    (d₀ : D2 z ε N F G H 4) (d₁ : D2 z ε (A*N+C b) F G H 2)
    (d₂ : D2 z ε (A^2*N+2*C b*A) F G H 0)
    (hf : d*F.coeff 6 = F.coeff 4) :
    Reading F G H ε m d R S n α β γ := by
  obtain ⟨rfl,hs,ht,ha,hb,hc,rfl,rfl⟩ := h
  obtain ⟨f₄,g₅,h₆⟩ := d₀
  obtain ⟨f₂,g₃,h₄⟩ := d₁
  obtain ⟨f₀,g₁',h₂'⟩ := d₂
  simp only [derivative_add,derivative_mul,derivative_C,derivative_pow,derivative_ofNat,
    eval_add,eval_mul,eval_pow,eval_C,eval_ofNat,hs,ht,ha,hb,hc,zero_add,add_zero,zero_mul,mul_zero] at f₂ f₀ g₃ g₁' h₄ h₂'
  rw [hs] at g₅
  rw [hs,ht] at h₆
  refine ⟨hf.trans f₄,f₄,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [f₂]; ring
  · rw [f₀]; ring
  · rw [g₅,g₀]; push_cast; linear_combination 2*N.eval z*n*he
  · rw [g₃,g₁]; push_cast; linear_combination 2*N.eval z*d*(n*α+β)*he
  · rw [g₁',g₂]; push_cast; linear_combination 2*N.eval z*d^2*(n*α^2+2*R*β)*he
  · rw [h₆,h₀]; push_cast; ring
  · rw [h₄,h₁]; push_cast; linear_combination 4*ε*N.eval z*d*β*n*he
  · rw [h₂',h₂]; push_cast
    linear_combination 4*ε*N.eval z*d^2*(2*n*α*β+β^2)*he

theorem Centre.read {c : K} (h : Centre Z N A b) (e : EndPoint z ε)
    (s : Site P Q (MvPolynomial.C ε*center z Z) J u)
    (r : Coords N A b z ε m d R S n α β γ) (hf : d*entry (center z Z) 4 6 =
      entry (center z Z) 5 4) :
    let W := MvPolynomial.C ε*center z Z
    let F := line 14 0 W
    let G := line 14 1 W
    Reading F (firstRow ε c F G) (secondRow ε F G (line 14 2 W)) ε m d R S n α β γ := by
  have ht : coeffX Z 7 = span K^0*(A^2*N+2*C b*A) := by rw [pow_zero,one_mul,h.seventh]
  apply r.reading e.sq (read_D2 e s h.fifth (by decide) rfl c)
    (read_D2 e s h.sixth (by decide) rfl c) (read_D2 e s ht (by decide) rfl c)
  rw [line_entry (d := 14) s.z (k := 4) (i := 0) (j := 6) rfl,line_entry (d := 14) s.z (k := 5) (i := 0) (j := 4) rfl,
    entry_scale,entry_scale,mul_left_comm,hf]

end J2.DoubleSeven
