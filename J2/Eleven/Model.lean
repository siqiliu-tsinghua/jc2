module

public import J2.Eleven.Lift

/-! # Simultaneous normalization of the elevenfold corner and its auxiliary polynomial -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Eleven
open Good

variable {K : Type*} [Field K] {f g l : Polynomial K}

section
variable {R S : Type*} [CommRing R] [CommRing S] {u v w : Polynomial R}

theorem Model.map (h : Model u v w) (φ : R →+* S) : Model (u.map φ) (v.map φ) (w.map φ) := by
  refine ⟨by simp [h.f0],by simp [h.g0],by simp [h.l0],natDegree_map_le.trans h.df,
    natDegree_map_le.trans h.dg,natDegree_map_le.trans h.dl,?_,?_,?_⟩
  · simpa only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
      Polynomial.map_ofNat,map_X,derivative_map] using congrArg (Polynomial.map φ) h.first
  · simpa only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_add,
      Polynomial.map_ofNat,map_X,derivative_map] using congrArg (Polynomial.map φ) h.second
  · simpa only [Next,_root_.map_mul,_root_.map_add,_root_.map_ofNat,← coeff_map,
      Polynomial.map_mul,Polynomial.map_pow,derivative_map] using congrArg φ h.third

theorem Model.of_map (φ : R →+* S) (hi : Function.Injective φ)
    (h : Model (u.map φ) (v.map φ) (w.map φ)) : Model u v w := by
  refine ⟨hi (by simpa using h.f0),hi (by simpa using h.g0),hi (by simpa using h.l0),
    by simpa [natDegree_map_eq_of_injective hi] using h.df,
    by simpa [natDegree_map_eq_of_injective hi] using h.dg,
    by simpa [natDegree_map_eq_of_injective hi] using h.dl,?_,?_,?_⟩
  · apply Polynomial.map_injective φ hi
    simpa only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
      Polynomial.map_ofNat,map_X,derivative_map] using h.first
  · apply Polynomial.map_injective φ hi
    simpa only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_add,
      Polynomial.map_ofNat,map_X,derivative_map] using h.second
  · unfold Next
    apply hi
    simpa only [Next,_root_.map_mul,_root_.map_add,_root_.map_ofNat,← coeff_map,
      Polynomial.map_mul,Polynomial.map_pow,derivative_map] using h.third
end

variable [CharZero K] [IsAlgClosed K]

theorem Corner.integral (h : Corner f g) (A : ValuationSubring K) :
    ∃ (d : K) (F G L : Polynomial A), d ≠ 0 ∧ F.map A.subtype = dilate d f ∧
      G.map A.subtype = dilate d g ∧ Model F G L ∧
      ∃ n : ℕ, n ≠ 0 ∧ (F.coeff n = 1 ∨ G.coeff n = 1 ∨ L.coeff n = 1) := by
  obtain ⟨l,hl⟩ := h.model
  have he := hl 1
  have hi : ∀ p : Polynomial K, dilate 1 p = p := fun p => by
    ext n; simp [coeff_dilate]
  simp only [hi] at he
  let p : Fin 3 → Polynomial K := ![f,g,l]
  have hd (i : Fin 3) : (p i).natDegree ≤ 14 := by
    fin_cases i
    · exact he.df.trans (by decide)
    · exact he.dg.trans (by decide)
    · exact he.dl
  have h0 (i : Fin 3) : (p i).coeff 0 = 1 := by
    fin_cases i
    · exact h.f0
    · exact h.g0
    · exact he.l0
  obtain ⟨d,q,hn,hq,i,n,hne,hu⟩ := integral_family A p hd h0
    ⟨0,show f.natDegree ≠ 0 by rw [h.df]; decide⟩
  refine ⟨d,q 0,q 1,q 2,hn,hq _,hq _,Model.of_map A.subtype (fun _ _ => Subtype.ext) ?_,
    n,hne,?_⟩
  · rw [hq,hq,hq]
    exact hl d
  · fin_cases i
    · exact .inl hu
    · exact .inr (.inl hu)
    · exact .inr (.inr hu)

end J2.Eleven
