module

public import J2.ThreeEightyFour.QuinticReduction
public import J2.Good.Closed

/-! # A nonconstant leading family and a nonzero variation in the residue field -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Polynomial Residue Poles Cluster CommonRow Good IsLocalRing

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f G : K[X]} {i : ℕ}

omit [IsAlgClosed K] [CharZero K]
variable {t u p q r s : K[X]} {n : ℕ} {a d : K}

variable {A : ValuationSubring K}

private theorem any_four {α : Type*} (f : Fin 4 → α) (a : α) :
    (∃ i, f i ≠ a) ↔ f 0 ≠ a ∨ f 1 ≠ a ∨ f 2 ≠ a ∨ f 3 ≠ a := by
  constructor
  · rintro ⟨i,hi⟩
    fin_cases i
    · exact .inl hi
    · exact .inr (.inl hi)
    · exact .inr (.inr (.inl hi))
    · exact .inr (.inr (.inr hi))
  · rintro (h|h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩

variable [IsAlgClosed K]

theorem Profile.integral (h : Profile f G t u) (A : ValuationSubring K) :
    ∃ (d : K) (V : Fin 4 → Polynomial (ResidueField A)), d ≠ 0 ∧
      (∀ i, RedPoly A (Good.dilate d (![f,G,t,u] i)) (V i)) ∧ ∃ i, V i ≠ 1 := by
  let L : Fin 4 → K[X] := ![f,G,t,u]
  have hd (i : Fin 4) : (L i).natDegree ≤ 15 := by
    fin_cases i
    · exact h.df.trans (by decide)
    · exact h.dg
    · exact h.dt.trans (by decide)
    · exact h.du.trans (by decide)
  have h₀ (i : Fin 4) : (L i).coeff 0 = 1 := by
    fin_cases i
    · exact h.f0
    · exact h.g0
    · exact h.t0
    · exact h.u0
  have hx : ∃ i, (L i).natDegree ≠ 0 := by
    obtain ⟨i,hi⟩ := (any_four L 1).mpr h.live
    exact ⟨i,fun he => hi (by rw [eq_C_of_natDegree_eq_zero he,h₀,map_one])⟩
  obtain ⟨d,V,hd,hV,i,j,hj,hi⟩ := integral_family A L hd h₀ hx
  refine ⟨d,fun l => (V l).map (residue A),hd,fun l => ⟨V l,hV l,rfl⟩,i,?_⟩
  intro he
  have hz := congrArg (fun p : Polynomial (ResidueField A) => p.coeff j) he
  simp [coeff_map,hi,coeff_one,hj] at hz

theorem specialize (A : ValuationSubring K) (h : Profile f G t u)
    (l : Layer n f G t u p q r s) :
    ∃ F G' T U P Q R S : Polynomial (ResidueField A),
      Profile F G' T U ∧ Layer n F G' T U P Q R S := by
  obtain ⟨d,V,hd,hV,hv⟩ := h.integral A
  have h₀ := h.resize hd
  have h₁ := l.resize hd
  let L : Fin 4 → K[X] :=
    ![Good.dilate d p,Good.dilate d q,Good.dilate d r,Good.dilate d s]
  obtain ⟨a,W,ha,hW,hw⟩ := weighted_family A L (fun _ => 1) (fun _ => by decide)
    ((any_four L 0).mpr h₁.live)
  simp only [pow_one] at hW
  exact ⟨V 0,V 1,V 2,V 3,W 0,W 1,W 2,W 3,
    h₀.reduce (hV 0) (hV 1) (hV 2) (hV 3) ((any_four V 1).mp hv),
    (h₁.scale ha).reduce (hV 0) (hV 1) (hV 2) (hV 3) (hW 0) (hW 1) (hW 2) (hW 3)
      ((any_four W 0).mp hw)⟩

end J2.ThreeEightyFour.Quintic
