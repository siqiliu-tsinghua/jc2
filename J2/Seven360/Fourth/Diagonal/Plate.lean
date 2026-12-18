module

public import J2.Seven360.Fourth.Diagonal.Parity

/-! # Reading the measurements from the diagonal coefficients -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial
open scoped Classical

namespace Fourth
namespace Diagonal

open LogBlock

variable {K : Type*} [Field K] {P Q R H G A B D S L U V : K[X]} {m n i j d k : ℕ} {a b : K}


variable {D' : Type*} [CommRing D'] {φ : K[X] → D'} {κ : K →+* D'}
    {p q r s u v : D'}

theorem Rule.focus (h : Rule φ κ A d p) (H : K[X]) :
    Rule (fun Q => φ (H*Q)) κ A d p := by
  refine ⟨fun P Q => ?_,fun a Q => ?_,fun P => ?_⟩
  · rw [mul_add,h.sum]
  · rw [mul_left_comm,h.scalar]
  rw [mul_left_comm,h.step,mul_left_comm H]

theorem Rule.reduce (h : Rule φ κ A 2 p) (hn : p^n = 0) (ha : X^(2*n) ∣ A*R-1)
    (H : K[X]) (i : ℕ) : φ (X^(2*i)*(R^i*H)) = p^i*φ H := by
  induction i generalizing H with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ,pow_add,pow_succ R,
      show X^(2*i)*X^2*(R^i*R*H) = X^(2*i)*(R^i*(X*(X*R*H))) by ring]
    rw [ih,h.stride hn ha,pow_succ,mul_assoc]

variable {O E Y Z : K[X]} {f g c : K}

structure Coefficients (A B L : K[X]) (f g : K) (O E Y Z : K[X]) : Prop where
  zero : ind K*diag 2 10 A B (X^5) = 0
  lead : ind K^2*diag 2 10 A B (X^4) = ind K^4*scalar f
  next : ind K^2*diag 2 10 A B (X^3*L) = ind K^4*scalar g
  odd : ind K^2*diag 2 10 A B (X^3) = ind K^3*image 3 O
  even : ind K^3*diag 2 10 A B (X^2*L) = ind K^4*image 3 E
  low : ind K^3*diag 2 10 A B (X^2) = ind K^3*image 6 Y
  high : ind K^3*diag 2 10 A B (X*L) = ind K^3*image 6 Z

theorem Coefficients.profile (h : Coefficients A B L f g O E Y Z)
    (hf : f ≠ 0) (hd : Bounds O E Y Z) (ha : A.eval 0 ≠ 0)
    (ht : L^2 = A+C a*X^2+C b*X^3+C c*X^4) : Profile a b c f g O E Y Z := by
  have hn := nil (X:K[X]) 10
  obtain ⟨R,hr⟩ := inverse_polynomial ha (2*10)
  have r : Rule (diag 2 10 A B) ((drop 10).comp C) A 2 (ind K) :=
    ⟨diag_add A B,fun a H => diag_mul A B H a,fun H => diag_step _ _ _ (by decide)⟩
  obtain ⟨s,t,u,v,hv⟩ := (r.focus (X^5)).laws hn hr ht
  refine ⟨hf,hd,s,t,u,v,Measurements.constraints ?_ hv (unit_scalar hf)⟩
  constructor
  · simpa using h.zero
  · rw [show X^5*(X*R) = X^(2*1)*(R^1*X^4) by ring,r.reduce hn hr,pow_one,
      ← mul_assoc,← sq,h.lead]
  · rw [show X^5*(L*R) = X^(2*1)*(R^1*(X^3*L)) by ring,r.reduce hn hr,pow_one,
      ← mul_assoc,← sq,h.next]
  · rw [show X^5*(X*R*(X*R)) = X^(2*2)*(R^2*X^3) by ring,r.reduce hn hr,h.odd]
  · rw [show X^5*(L*R*(X*R)) = X^(2*2)*(R^2*(X^2*L)) by ring,r.reduce hn hr,← mul_assoc,
      ← pow_succ',h.even]
  · rw [show X^5*(X*R*(X*R*(X*R))) = X^(2*3)*(R^3*X^2) by ring,r.reduce hn hr,h.low]
  rw [show X^5*(L*R*(X*R*(X*R))) = X^(2*3)*(R^3*(X*L)) by ring,r.reduce hn hr,h.high]

end Diagonal

end Fourth

end J2.Seven360
