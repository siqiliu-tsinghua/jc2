module

public import J2.Eleven.Normalize
public import J2.Good.Newton

/-! # Nonzero low coefficients of the cube root at every elevenfold corner -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Eleven
open Good

variable {K : Type*} [Field K] {f g l : Polynomial K}
open IsLocalRing

variable [CharZero K] [IsAlgClosed K]

theorem third_unit {R : Type*} [CommRing R] [IsLocalRing R]
    [CharP (ResidueField R) 19] : ∃ b : R, 3*b = 1 := by
  apply IsUnit.exists_right_inv
  rw [← residue_ne_zero_iff_isUnit,map_ofNat]
  have hn : ((3:ℕ) : ResidueField R) ≠ 0 := by
    rw [← Nat.cast_zero (R := ResidueField R),Ne,CharP.natCast_eq_natCast _ 19]
    decide
  simpa using hn

/-- The same integral coefficients agree with both the original and the reduced jet. -/
theorem Corner.cube (h : Corner f g) {q : ℕ} (hc : GD.Jet 1 3 q f l) (hq : q ≤ 19) :
    ∃ (A : ValuationSubring K) (d : K) (F G H : Polynomial A) (i j k : ℕ),
      CharP (ResidueField A) 19 ∧ d ≠ 0 ∧
      ((i = 2 ∧ j = 9 ∧ k = 7) ∨ (i = 7 ∧ j = 3 ∧ k = 15)) ∧
      F.map A.subtype = Good.dilate d f ∧ G.map A.subtype = Good.dilate d g ∧
      F.map (residue A) = (1+X)^i ∧ G.map (residue A) = (1+X)^j ∧
      ∀ n < q, A.subtype (H.coeff n) = l.coeff n*d^n ∧
        residue A (H.coeff n) = (k.choose n : ResidueField A) := by
  obtain ⟨A,d,F,G,hA,hd,hF,hG,hs⟩ := h.normalized
  obtain ⟨b,hb⟩ := third_unit (R := A)
  have hb' : ((3:ℕ):A)*b = 1 := by simpa using hb
  have hj : GD.Jet 1 3 q (F.map A.subtype) (Good.dilate d l) := by
    rw [hF]; exact jet_dilate hc d
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  obtain ⟨i,j,k,hr,hf,hg,hk⟩ : ∃ i j k : ℕ,
      ((i = 2 ∧ j = 9 ∧ k = 7) ∨ (i = 7 ∧ j = 3 ∧ k = 15)) ∧
      F.map (residue A) = (1+X)^i ∧ G.map (residue A) = (1+X)^j ∧
      GD.Jet 1 3 q (F.map (residue A)) ((1+X)^k) := by
    rcases hs with ⟨hf,hg⟩|⟨hf,hg⟩
    · refine ⟨2,9,7,.inl ⟨rfl,rfl,rfl⟩,hf,hg,?_⟩
      rw [hf]
      exact binomial (t := 1) (by decide) (by decide) hq
    · refine ⟨7,3,15,.inr ⟨rfl,rfl,rfl⟩,hf,hg,?_⟩
      rw [hf]
      exact binomial (t := 2) (by decide) (by decide) hq
  refine ⟨A,d,F,G,approx 1 3 b F q,i,j,k,hA,hd,hr,hF,hG,hf,hg,fun n hn => ?_⟩
  rw [approx_coeff _ F hb' hj n hn,approx_coeff _ F hb' hk n hn,
    coeff_dilate,coeff_one_add_X_pow]
  exact ⟨rfl,rfl⟩

theorem Corner.cube_nonzero (h : Corner f g) {q : ℕ} (hc : GD.Jet 1 3 q f l)
    {n : ℕ} (hn : n < q) (h7 : n ≤ 7) : l.coeff n ≠ 0 := by
  obtain ⟨A,d,_,_,H,i,j,k,hA,_,hs,_,_,_,_,ht⟩ :=
    h.cube (hc.lower hn) (by omega)
  obtain ⟨h₁,h₂⟩ := ht n (by omega)
  intro hz
  have he : H.coeff n = 0 := Subtype.ext (by rw [hz,zero_mul] at h₁; exact h₁)
  rw [he,map_zero,← Nat.cast_zero (R := ResidueField A),CharP.natCast_eq_natCast _ 19] at h₂
  rcases hs with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> interval_cases n <;> exact absurd h₂ (by decide +kernel)

end J2.Eleven
