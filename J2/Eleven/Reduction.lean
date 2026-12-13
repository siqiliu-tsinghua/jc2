module

public import J2.Eleven.Quotient
public import J2.Good.Projective

/-! # The second angular equation descends to the residue field -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Eleven
open Good

variable {K : Type*} [Field K] {f g l : Polynomial K} {A U : Polynomial K} {r s t b : K}
open IsLocalRing

theorem constraint_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (A U : Polynomial R) (r s t b : R) :
    (constraint A U r s t b).map φ =
      constraint (A.map φ) (U.map φ) (φ r) (φ s) (φ t) (φ b) := by
  simp only [constraint,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_ofNat,
    Polynomial.map_sub,Polynomial.map_add,map_C,map_X,derivative_map]

theorem constraint_hom (A U : Polynomial K) (r s t b c : K) :
    constraint A (C c * U) (r*c) (s*c) (t*c) (b*c) = C c * constraint A U r s t b := by
  simp only [constraint,map_mul,derivative_C_mul]
  ring

theorem constraint_scale (A U : Polynomial K) (r s t b c : K) :
    constraint (C c*A) U r s t b = C (c^2)*constraint A U r s t b := by
  simp only [constraint,map_pow,derivative_C_mul]
  ring

theorem constraint_dilate (A U : Polynomial K) (r s t b d : K) :
    constraint (Good.dilate d A) (C (d^2)*Good.dilate d U) (r*d^2) (s*d) t (b*d) =
      C (d^2)*Good.dilate d (constraint A U r s t b) := by
  simp only [constraint, derivative_C_mul]
  simp only [map_mul,map_add,map_pow,map_sub,map_ofNat,
    derivative_dilate,derivative_C_mul,dilate_C,dilate_X]
  ring

theorem descend [IsAlgClosed K] (R : ValuationSubring K) [CharP (ResidueField R) 19]
    (F : Polynomial R) {i j : ℕ}
    (hij : i = 2 ∨ i = 7) (he : i+j = 9) (hf : F.map (residue R) = base i j)
    (hu : U.natDegree ≤ 13) (hr : r ≠ 0) (hs : r*t = s^2)
    (hd : (constraint (F.map R.subtype) U r s t b).natDegree ≤ 12) : False := by
  let u : Fin 4 → K := ![r,s,t,b]
  obtain ⟨c,v,q,_,hv,hq,hne⟩ := projective R (u := u) ⟨0,hr⟩ U
  have h₀ : R.subtype (v 0) = r*c := hv 0
  have h₁ : R.subtype (v 1) = s*c := hv 1
  have h₂ : R.subtype (v 2) = t*c := hv 2
  have h₃ : R.subtype (v 3) = b*c := hv 3
  have hx : v 0 * v 2 = v 1 ^ 2 := by
    apply R.subtype_injective
    rw [map_mul,map_pow,h₀,h₁,h₂]
    linear_combination c^2*hs
  have hl : q.natDegree ≤ 13 := by
    rw [← natDegree_map_eq_of_injective R.subtype_injective q,hq]
    exact (natDegree_C_mul_le _ _).trans hu
  have h : (constraint F q (v 0) (v 1) (v 2) (v 3)).natDegree ≤ 12 := by
    rw [← natDegree_map_eq_of_injective R.subtype_injective, constraint_map,hq,h₀,h₁,h₂,h₃,
      constraint_hom]
    exact (natDegree_C_mul_le _ _).trans hd
  have hh := (natDegree_map_le (f := residue R)).trans h
  rw [constraint_map,hf] at hh
  obtain ⟨z₀,z₁,z₂,z₃,hz⟩ := base_zero hij he hh (by rw [← map_mul,← map_pow,hx])
    (natDegree_map_le.trans hl)
  rcases hne with ⟨k,hk⟩|hne
  · apply hk
    fin_cases k <;> assumption
  · exact hne hz

end J2.Eleven
