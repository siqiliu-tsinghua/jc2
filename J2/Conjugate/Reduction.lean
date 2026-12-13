module

public import J2.Conjugate.Cone

/-! # Descent for the extra quadratic term -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Conjugate

variable {K : Type*} [Field K] {f g l : Polynomial K} {A U : Polynomial K} {r s t b : K} {B N p q S T : Polynomial K} {κ k c : K} {m : ℕ}
open Eleven Good
open IsLocalRing

theorem cone_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (A U : Polynomial R) (r c : R) :
    (cone A U r c).map φ = cone (A.map φ) (U.map φ) (φ r) (φ c) := by
  simp only [cone,Polynomial.map_mul,Polynomial.map_ofNat,Polynomial.map_sub,
    Polynomial.map_add,map_C,map_X,derivative_map,constraint_map,map_zero]

theorem cone_hom (A U : Polynomial K) (r c d : K) :
    cone A (C d * U) (r*d) (c*d) = C d * cone A U r c := by
  have hh := constraint_hom A U r 0 0 0 d
  rw [zero_mul] at hh
  rw [cone,hh,map_mul,cone]
  ring

theorem cone_scale (A U : Polynomial K) (r c d : K) :
    cone (C d*A) U r c = C (d^2)*cone A U r c := by
  rw [cone,cone,constraint_scale,derivative_C_mul,map_pow]
  ring

theorem cone_dilate (A U : Polynomial K) (r c d : K) :
    cone (Good.dilate d A) (C (d^2)*Good.dilate d U) (r*d^2) (c*d) =
      C d*Good.dilate d (cone A U r c) := by
  have hh := constraint_dilate A U r 0 0 0 d
  rw [zero_mul] at hh
  rw [cone,cone,hh]
  simp only [map_mul,map_add,map_pow,map_sub,map_ofNat,derivative_dilate,dilate_C,dilate_X]
  ring

theorem descend [IsAlgClosed K] (R : ValuationSubring K) [CharP (ResidueField R) 19]
    (F : Polynomial R) {i j : ℕ}
    (hij : i = 2 ∨ i = 7) (he : i+j = 9) (hf : F.map (residue R) = base i j)
    (hu : U.natDegree ≤ 13) (hc : c ≠ 0)
    (hd : (cone (F.map R.subtype) U r c).natDegree ≤ 13) : False := by
  let u : Fin 2 → K := ![r,c]
  obtain ⟨d,v,q,_,hv,hq,hne⟩ := projective R (u := u) ⟨1,hc⟩ U
  have h₀ : R.subtype (v 0) = r*d := hv 0
  have h₁ : R.subtype (v 1) = c*d := hv 1
  have hl : q.natDegree ≤ 13 := by
    rw [← natDegree_map_eq_of_injective R.subtype_injective q,hq]
    exact (natDegree_C_mul_le ..).trans hu
  have h : (cone F q (v 0) (v 1)).natDegree ≤ 13 := by
    rw [← natDegree_map_eq_of_injective R.subtype_injective,cone_map,hq,h₀,h₁,cone_hom]
    exact (natDegree_C_mul_le ..).trans hd
  have hh := (natDegree_map_le (f := residue R)).trans h
  rw [cone_map,hf] at hh
  obtain ⟨z₀,z₁,hz⟩ := cone_zero hij he hh (natDegree_map_le.trans hl)
  rcases hne with ⟨k,hk⟩|hne
  · apply hk
    fin_cases k <;> assumption
  · exact hne hz

theorem obstruction [CharZero K] [IsAlgClosed K]
    (h : Corner (reflect 9 A) g) (hA : A.natDegree ≤ 9)
    (hu : U.natDegree ≤ 13) (hc : c ≠ 0)
    (hd : (cone A U r c).natDegree ≤ 13) : False := by
  obtain ⟨R,d,F,_,hR,hd',hf,_,he⟩ := h.normalized
  obtain ⟨i,j,hij,h₉,hh⟩ : ∃ i j, (i = 2 ∨ i = 7) ∧ i+j = 9 ∧
      (reflect 9 F).map (residue R) = base i j := by
    rw [← reflect_map]
    rcases he with ⟨h,_⟩|⟨h,_⟩
    · exact ⟨7,2,Or.inr rfl,rfl,by rw [h]; exact reflect_base 7 2⟩
    · exact ⟨2,7,Or.inl rfl,rfl,by rw [h]; exact reflect_base 2 7⟩
  let e := d⁻¹
  apply descend R (reflect 9 F) hij h₉ hh (U := C (e^2)*Good.dilate e U)
    (r := r*e^2) (c := c*e)
  · exact (natDegree_C_mul_le ..).trans ((dilate_degree ..).trans hu)
  · exact mul_ne_zero hc (inv_ne_zero hd')
  · rw [← reflect_map,hf,reflect_dilated hA hd',cone_scale]
    apply (natDegree_C_mul_le ..).trans
    change (cone (Good.dilate e A) _ _ _).natDegree ≤ 13
    rw [cone_dilate]
    exact (natDegree_C_mul_le ..).trans ((dilate_degree ..).trans hd)

end J2.Conjugate
