module

public import J2.Eleven372.Read
public import J2.Eleven372.Boundary
public import J2.Good.Polynomial

/-! # Reduction of the two endpoint values of the light quadratic -/

@[expose] public section
noncomputable section
namespace J2.Eleven372
open Polynomial Poles Residue
open scoped Classical

open IsLocalRing Good

variable {K : Type*} [Field K] [IsAlgClosed K] {P Q R : Plane K} {f : K[X]}
    {a b t u v w y z J : K}
    (A : ValuationSubring K) [CharP (ResidueField A) 19]

namespace Mother

theorem Rows.project (h : Rows 1 a t u v w y z) :
    ∃ (x : K) (d p q : ResidueField A), x ≠ 0 ∧ d ≠ 0 ∧ p ≠ 0 ∧
      Red A x d ∧ Red A (a*x) p ∧ Red A (t*x) q ∧ (q+d)^7+q^7 = 0 := by
  let l : Fin 8 → K := ![1,a,t,u,v,w,y,z]
  let n : Fin 8 → ℕ := ![1,1,1,5,4,3,2,1]
  obtain ⟨x,hx,hm,i,hi⟩ := weighted A l n (by intro i;fin_cases i <;> simp [n])
    ⟨0,one_ne_zero⟩
  let L : Fin 8 → A := fun j => ⟨l j*x^n j,hm j⟩
  have he : Rows (L 0) (L 1) (L 2) (L 3) (L 4) (L 5) (L 6) (L 7) := by
    apply Rows.of_map A.subtype A.subtype_injective
    change Rows (1*x^1) (a*x^1) (t*x^1) (u*x^5) (v*x^4) (w*x^3) (y*x^2) (z*x^1)
    simpa only [pow_one,one_mul] using h.scale x
  let r := residue A
  have hr := he.map r
  have hd : r (L 0) ≠ 0 := by
    intro hd
    rw [hd] at hr
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hr.boundary
    have hn : r (L i) ≠ 0 := by
      rw [show L i = 1 from Subtype.ext hi,map_one]
      exact one_ne_zero
    apply hn
    fin_cases i <;> assumption
  refine ⟨x,_,_,_,hx,hd,hr.apart hd,⟨L 0,?_,rfl⟩,⟨L 1,?_,rfl⟩,⟨L 2,?_,rfl⟩,hr.sevens⟩
  · change 1*x^1 = x;ring
  · change a*x^1 = a*x;ring
  change t*x^1 = t*x;ring

end Mother

theorem Pair.project [CharZero K] (h : Pair P Q R f J a b) :
    ∃ (p q : ResidueField A), Red A a p ∧ Red A b q ∧ p ≠ 0 ∧ q ≠ 0 ∧
      p+q ≠ 0 ∧ (p+q)^7+q^7 = 0 := by
  obtain ⟨t,u,v,w,y,z,hb,H⟩ := Mother.collect h
  obtain ⟨x,d,p,q,hx,hd,hp,hr,ha,ht,hs⟩ := H.project A
  have h₁ := ha.divide hr hd a (mul_comm ..)
  have h₂ := ht.divide hr hd t (mul_comm ..)
  have hu : p/d ≠ 0 := div_ne_zero hp hd
  have hh : (p/d+p/d*(q/d))^7+(p/d*(q/d))^7 = 0 := by
    rw [show p/d+p/d*(q/d) = (p/d^2)*(q+d) by field_simp;ring,
      show p/d*(q/d) = (p/d^2)*q by field_simp,mul_pow,mul_pow,← mul_add,hs,mul_zero]
  rw [hb]
  refine ⟨_,_,h₁,h₁.mul h₂,hu,?_,?_,hh⟩
  · intro he
    exact pow_ne_zero 7 hu (by simpa [he] using hh)
  intro he
  have hh' := eq_zero_of_pow_eq_zero (n := 7) (show (p/d*(q/d))^7 = 0 by
    simpa only [he,zero_pow (by decide : 7 ≠ 0),zero_add] using hh)
  exact hu (by simpa [hh'] using he)

end J2.Eleven372
