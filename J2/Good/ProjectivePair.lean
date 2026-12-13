module

public import J2.Good.Dilation

/-! # A common scale for two polynomials and one scalar -/

@[expose] public section
noncomputable section
namespace J2.Good
open Polynomial

variable {K E : Type*} [Field K] [Field E] {A : ValuationSubring K}
  {p : Polynomial K} {c d : K}

theorem lift_multiple (hi : ∀ i ≤ p.natDegree, p.coeff i*d ∈ A) :
    ∃ P : Polynomial A, P.map A.subtype = C d*p := by
  suffices C d*p ∈ lifts A.subtype from this
  rw [lifts_iff_coeff_lifts]
  intro i
  rw [coeff_C_mul,mul_comm]
  refine ⟨⟨p.coeff i*d,?_⟩,rfl⟩
  by_cases h : i ≤ p.natDegree
  · exact hi i h
  rw [coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]
  exact A.zero_mem

theorem survives (φ : A →+* E) {P : Polynomial A} (he : P.map A.subtype = C d*p)
    {i : ℕ} (hi : p.coeff i*d = 1) : P.map φ ≠ 0 := by
  have hu : P.coeff i = 1 := by
    apply A.subtype_injective
    rw [← coeff_map,he,coeff_C_mul,mul_comm,hi,map_one]
  intro hz
  have hh := congrArg (fun q => coeff q i) hz
  rw [coeff_map,hu,map_one,coeff_zero] at hh
  exact one_ne_zero hh

theorem projective_pair [IsAlgClosed K] (φ : A →+* E) (hc : c ≠ 0) (p q : Polynomial K) :
    ∃ (d : K) (e : A) (P Q : Polynomial A), d ≠ 0 ∧ A.subtype e = d*c ∧
    P.map A.subtype = C d*p ∧ Q.map A.subtype = C d*q ∧
    (φ e ≠ 0 ∨ P.map φ ≠ 0 ∨ Q.map φ ≠ 0) := by
  let I := Option (Fin (p.natDegree+1) ⊕ Fin (q.natDegree+1))
  let u : I → K := fun i => match i with
    | none => c
    | some (.inl j) => p.coeff j.val
    | some (.inr j) => q.coeff j.val
  obtain ⟨d,hd,hm,i,hi⟩ := weighted A u (fun _ => 1) (fun _ => Nat.one_pos) ⟨none,hc⟩
  simp only [pow_one] at hm hi
  let e : A := ⟨c*d,hm none⟩
  obtain ⟨P,hP⟩ := lift_multiple (A := A) (p := p) (d := d)
    (fun j hj => hm (some (.inl ⟨j,Nat.lt_succ_of_le hj⟩)))
  obtain ⟨Q,hQ⟩ := lift_multiple (A := A) (p := q) (d := d)
    (fun j hj => hm (some (.inr ⟨j,Nat.lt_succ_of_le hj⟩)))
  refine ⟨d,e,P,Q,hd,mul_comm ..,hP,hQ,?_⟩
  rcases i with _|j
  · left
    rw [show e = 1 from Subtype.ext hi,map_one]
    exact one_ne_zero
  cases j with
  | inl j => exact Or.inr (Or.inl (survives φ hP (i := j.val) hi))
  | inr j => exact Or.inr (Or.inr (survives φ hQ (i := j.val) hi))

end J2.Good
