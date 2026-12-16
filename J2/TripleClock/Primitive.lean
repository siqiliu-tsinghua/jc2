module

public import J2.TripleClock.Scale
public import J2.Good.Closed

/-! # Simultaneous primitive reduction of monic polynomials and marked points -/

@[expose] public section
noncomputable section
namespace J2.TripleClock
open Polynomial Eightfold Eightfold.Mother

variable {K : Type*} [Field K] {F L R V H S T : K[X]} {a b c d e z w u k l j : K}
    {i n m : ℕ}
open Good IsLocalRing

variable {A : ValuationSubring K} {Z W U E : ResidueField A}
    {P Q B : Polynomial (ResidueField A)}

theorem monic_red (h : RedPoly A F P) (hf : F.Monic) (hn : F.natDegree = n) :
    P.Monic ∧ P.natDegree = n := by
  have hd := h.degree hn.le
  have hc : P.coeff n = 1 := (h.coeff n).eq (Red.one A) (by rw [← hn,hf.coeff_natDegree])
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n hd hc,
    natDegree_eq_of_le_of_coeff_ne_zero hd (hc.trans_ne one_ne_zero)⟩

theorem integral (hd : d ≠ 0) (hf : F.Monic) (hn : F.natDegree = n)
    (hc : ∀ i < n, F.coeff i*d^(n-i) ∈ A) :
    ∃ P, RedPoly A (scale n d F) P := by
  apply RedPoly.of_integral
  intro i
  rcases lt_trichotomy i n with hi|rfl|hi
  · rw [scale_coeff hd hi.le]; exact hc _ hi
  · rw [scale_coeff hd le_rfl,Nat.sub_self,pow_zero,mul_one,← hn,hf.coeff_natDegree]
    exact A.one_mem
  rw [coeff_eq_zero_of_natDegree_lt ((scale_monic hd hf hn).2.trans_lt hi)]
  exact A.zero_mem

/-- Give the two roots and the nonleading coefficients of each monic
polynomial a common scale, preserving at least one of those coordinates. -/
theorem normalize [IsAlgClosed K] (A : ValuationSubring K) (hz : z ≠ 0) (w : K)
    {ι : Type} [Fintype ι] (f : ι → K[X]) (N : ι → ℕ)
    (hm : ∀ i, (f i).Monic) (hn : ∀ i, (f i).natDegree = N i) :
    ∃ (d : K) (Z W : ResidueField A) (g : ι → Polynomial (ResidueField A)), d ≠ 0 ∧
      Red A (z*d) Z ∧ Red A (w*d) W ∧ (∀ i, RedPoly A (scale (N i) d (f i)) (g i)) ∧
      (Z = 0 → W = 0 → (∀ i, g i = X^(N i)) → False) := by
  let I := Bool ⊕ (Σ i : ι, Fin (N i))
  let c : I → K := Sum.elim (fun b => if b then z else w) fun i => (f i.1).coeff i.2.val
  let wt : I → ℕ := Sum.elim (fun _ => 1) fun i => N i.1-i.2.val
  have hw (i : I) : 0 < wt i := by
    rcases i with i|⟨i,j⟩
    · exact Nat.one_pos
    exact Nat.sub_pos_of_lt j.isLt
  obtain ⟨d,hd,ha,i,hi⟩ := weighted A c wt hw ⟨.inl true,hz⟩
  obtain ⟨Z,hZ⟩ := Red.exists_of_mem (A := A) (u := z*d) (by
    simpa [c,wt] using ha (.inl true))
  obtain ⟨W,hW⟩ := Red.exists_of_mem (A := A) (u := w*d) (by
    simpa [c,wt] using ha (.inl false))
  choose g hg using fun i => integral (A := A) hd (hm i) (hn i)
    (fun j hj => ha (.inr ⟨i,⟨j,hj⟩⟩))
  refine ⟨d,Z,W,g,hd,hZ,hW,hg,?_⟩
  rintro rfl rfl he
  apply zero_ne_one (α := ResidueField A)
  rcases i with i|⟨i,j⟩
  · cases i
    · exact hW.eq (Red.one A) (by simpa [c,wt] using hi)
    · exact hZ.eq (Red.one A) (by simpa [c,wt] using hi)
  have hx := (hg i).coeff j.val
  rw [he,coeff_X_pow,ite_eq_right j.isLt.ne,scale_coeff hd j.isLt.le] at hx
  exact hx.eq (Red.one A) hi

end J2.TripleClock
