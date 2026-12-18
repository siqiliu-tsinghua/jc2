module

public import J2.Seven360.Cubic.Pair
public import J2.RatioMoment.Balance
public import J2.Residue.Half

/-! # The two rational moment expansions at a full crossing -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Cubic

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}

variable {v c γ u o : ℕ} {G : Plane K}


open PairColumns

omit [IsAlgClosed K] in
theorem series (h : Branch P Q H z 72 3 5 51 18 3 1 3 2 7)
    (hp : Top (axis 1) P 54) (hq : Top (axis 1) Q 90) :
    ∃ U V J, Face 3 5 3 2 18 U V (GD.unitLeading (col H)) J ∧
      Series Q (P^2) V (U^2) 90 3 1 6 ∧
      ∀ {A R}, Fraction P Q 54 A R → ∃ T W, Piece U V T W 54 300 ∧
        Expansion (slice R 53) (A*slice P 54) (slice W 53) 9 300 := by
  obtain ⟨a,b,J,ha,hb,hf⟩ := Cover.face_coordinates h
  have h₁ := h.leading_left.bound
  have h₂ := h.leading_right.bound
  refine ⟨_,_,_,hf,?_,?_⟩
  · intro A R j N hN hr
    have ht : (slice (MvPolynomial.C b*reindex (mixed (↑(3:ℕ)) (↑(1:ℕ))) (↑(5*3:ℕ)) 1 Q) 90).eval 0 = 1 := by
      rw [slice_border,hf.second,← (show ((GD.unitLeading (col H))^5).natDegree = 90 by
        rw [natDegree_pow,hf.degree]),coeff_natDegree,(hf.monic.pow 5).leadingCoeff]
    have hy := (bound_y K (mixed (↑(3:ℕ)) (↑(1:ℕ)))).pow j
    have hu : Bound (mixed (↑(3:ℕ)) (↑(1:ℕ))) (y K^j*P^2) (↑(j*3+2*(3*3):ℕ)) := by
      simpa only [Nat.cast_add,Nat.cast_mul,mixed_one] using hy.mul (h₁.pow 2)
    obtain ⟨T,W,hw,_,hx⟩ := hr.cover hq (by decide) (by decide : 0 < 1) h₂ hu hb
      (pow_ne_zero 2 ha) (e := 6+3*j) (by omega) hN (ht.trans_ne one_ne_zero)
    have hh : (↑(j*3+2*(3*3):ℕ):ℤ) = j*(mixed (↑(3:ℕ)) (↑(1:ℕ))) 1+↑(2*(3*3):ℕ) := by simp
    have hu' : Bound (mixed (↑(3:ℕ)) (↑(1:ℕ))) (P^2) (↑(2*(3*3):ℕ)) := by
      rw [Nat.cast_mul]
      exact h₁.pow 2
    rw [hh,hy.reindex_mul hu',reindex_ypow,mul_left_comm (MvPolynomial.C (a^2)),
      Nat.cast_mul (α := ℤ) 2,h₁.reindex_pow,map_pow,← mul_pow] at hw
    exact ⟨T,W,hw,hx⟩
  intro A R hr
  have ht : (slice (MvPolynomial.C a*reindex (mixed (↑(3:ℕ)) (↑(1:ℕ))) (↑(3*3:ℕ)) 1 P) 54).eval 0 = 1 := by
    simpa using hf.power_top 1
  obtain ⟨T,W,hw,_,hx⟩ := hr.cover hp (by decide) (by decide : 0 < 1) h₁ h₂ ha hb
    (e := 9) rfl (by decide : 0 < 300) (ht.trans_ne one_ne_zero)
  simpa only [Polynomial.expand_one,AlgHom.id_apply] using
    (show ∃ T W, Piece _ _ T W 54 300 ∧ Expansion _ _ (slice W 53) 9 300 from ⟨T,W,hw,hx⟩)

end Cubic

end J2.Seven360
