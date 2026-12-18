module

public import J2.Twenty345.Symmetry.Interpolate

/-! # The only undetermined coefficients after interpolation -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Symmetry.Interpolate
open Polynomial ClockReduction TwoFiftyFive.Triple Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K]
    {s : Finset K} {m : K → ℕ} {c v j s₀ u p q b k h : K} {f A U : K[X]}

omit [CharZero K] in
theorem leading {W : K[X]} {n : ℕ} (hm : W.Monic) (hd : W.natDegree = n) : W.coeff n = 1 :=
  hd ▸ hm.coeff_natDegree

theorem forms (g : Link f s m j c A U v)
    (hT : (nodes (group f 3)).comp (X+C (s₀+u)) = F u p q b)
    (hA : A = C k*(X-C (s₀+u))) (hU : U = C h*(X-C (s₀-u))) :
    ∃ a d B C₀ D : K, a ≠ 0 ∧ d ≠ 0 ∧ 1+B ≠ 0 ∧
      C a*(part s id m 1).comp (X+C (s₀+u)) = L u p q b B ∧
      C d*(part s id m 0).comp (X+C (s₀+u)) = G u p q b C₀ D := by
  obtain ⟨a,d,ha,hd,hl,hg⟩ := scales g hT hA hU
  let Z := X+C (s₀+u)
  have hdeg (i : ℕ) : ((part s id m i).comp Z).natDegree = num s m i := by
    rw [natDegree_comp,part_degree,show Z.natDegree = 1 from natDegree_X_add_C _,mul_one]
  have hmon (i : ℕ) : ((part s id m i).comp Z).Monic :=
    (part_monic ..).comp (monic_X_add_C _) (by rw [show Z.natDegree = 1 from natDegree_X_add_C _];decide)
  dsimp only [Z] at hdeg hmon
  have hF : (F u p q b).natDegree = 5 := by
    rw [← hT,← g.triples,hdeg,g.shape.triples]
  have hF' : (F u p q b).Monic := by rw [← hT,← g.triples]; exact hmon 3
  have hm := (monic_X_pow (R := K) 3).mul ((monic_X_add_C (2*u)).pow 2)
  have h₁ : (X^3*(X+C (2*u))^2).natDegree = 5 := by
    rw [(monic_X_pow (R := K) 3).natDegree_mul ((monic_X_add_C _).pow 2)]
    norm_num only [natDegree_X,natDegree_pow,natDegree_X_add_C]
  have h₂ : (X^5*(X+C (2*u))).natDegree = 6 := by
    rw [(monic_X_pow (R := K) 5).natDegree_mul (monic_X_add_C _)]
    norm_num only [natDegree_X,natDegree_pow,natDegree_X_add_C]
  obtain ⟨Q,hQ,hL⟩ := bounded (n := 0) hF
    (by rw [natDegree_C_mul ha,hdeg,g.shape.singles]) h₁ hl
  obtain ⟨R,hR,hG⟩ := bounded (n := 1) hF
    (by rw [natDegree_C_mul hd,hdeg,g.shape.extra]) h₂ hg
  obtain ⟨B,rfl⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hQ)
  obtain ⟨C₀,D,he⟩ := exists_eq_X_add_C_of_natDegree_le_one hR
  rw [he] at hG
  refine ⟨a,d,B,C₀,D,ha,hd,?_,hL,hG⟩
  have he' := congrArg (fun P : K[X] => P.coeff 5) hL
  simp only [coeff_C_mul,coeff_add,leading (hmon 1) ((hdeg 1).trans g.shape.singles),
    leading hm h₁,leading hF' hF,mul_one] at he'
  exact he'.symm.trans_ne ha

end J2.Twenty345.Symmetry.Interpolate
