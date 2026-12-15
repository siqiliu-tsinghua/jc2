module

public import J2.Fourteen.Sheet

/-! # The first four terms of a fourth power and their specialization -/

@[expose] public section
noncomputable section
namespace J2.SixMark
open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S] {f g w : R[X]}
variable {σ : ℕ → R} {z u v c k a b τ : R} {i j n : ℕ}

open Check

theorem value_map (φ : R →+* S) (σ : ℕ → R) (n : ℕ) :
    value (φ ∘ σ) n = φ (value σ n) := by
  simp only [value]
  split
  · rw [map_zero]
  rw [map_list_prod,List.map_map]

theorem eval_map (φ : R →+* S) (σ : ℕ → R) (r : Check.Sum) :
    Check.eval (φ ∘ σ) r = φ (Check.eval σ r) := by
  induction r with
  | nil => exact (map_zero φ).symm
  | cons t r ih =>
    obtain ⟨m,b⟩ := t
    rw [Check.eval,Check.eval,ih,value_map,map_add,map_mul,map_intCast]

def atRoot (u v c k a b τ : R) : ℕ → R := fun j =>
  if j = 2 then u else if j = 3 then v else if j = 5 then k else if j = 7 then a else
  if j = 11 then b else if j = 13 then c else τ

theorem atRoot_map (φ : R →+* S) :
    φ ∘ atRoot u v c k a b τ = atRoot (φ u) (φ v) (φ c) (φ k) (φ a) (φ b) (φ τ) := by
  funext j
  simp only [Function.comp_apply,atRoot]
  split_ifs <;> rfl

def quart (u v c k a b : R) : R[X] :=
  1+C (4*u)*X + C (4*v+6*u^2)*X^2+C (4*c+12*u*v+4*u^3)*X^3+
    C (4*k+12*u*c+6*v^2+12*u^2*v+u^4)*X^4 + C a*X^5+C b*X^6

def polynomial (z u v c k a b τ : R) : R[X] :=
  quart (z*u) (z^2*v) (z^4*c) (z^4*k) (z^5*a) (z^6*b)*(1+C τ*X^5)

theorem polynomial_map (φ : R →+* S) :
    (polynomial z u v c k a b τ).map φ =
      polynomial (φ z) (φ u) (φ v) (φ c) (φ k) (φ a) (φ b) (φ τ) := by
  simp only [polynomial,quart,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_one,Polynomial.map_ofNat,map_C,map_X,map_mul,map_add,map_pow,map_ofNat]

end J2.SixMark
