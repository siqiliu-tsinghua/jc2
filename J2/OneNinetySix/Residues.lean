module

public import J2.OneNinetySix.Irreducible

/-! # All the leading coefficients at the chosen place -/

@[expose] public section
noncomputable section
namespace J2.OneNinetySix
open Good IsLocalRing

variable {K : Type*} [Field K] {A : ValuationSubring K} {P Q : Plane K}
  {b z r s u v w J c d t D E : K}

theorem next_red [CharP (ResidueField A) 1009] (hb : Red A b 342)
    (he : slope b*z+intercept b = 0) : Red A z 407 := by
  have hp : (1009 : ResidueField A) = 0 := CharP.cast_eq_zero _ 1009
  have hs : Red A (slope b) 784 := by
    refine (((((Red.lit A 21504).neg.mul (hb.pow 2)).add ((Red.lit A 16128).mul hb)).sub
      (Red.lit A 2800))).transport rfl ?_
    linear_combination 2487296*hp
  have hi : Red A (intercept b) (intercept 342) :=
    (((((Red.lit A 7168).mul (hb.pow 3)).sub ((Red.lit A 6720).mul (hb.pow 2))).add
      ((Red.lit A 2016).mul hb)).sub (Red.lit A 195))
  refine hi.neg.solve hs ?_ (eq_neg_of_add_eq_zero_left he) ?_
  · rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 1009]; decide
  · unfold intercept
    linear_combination 283396541*hp

theorem Head.residues [CharZero K] (g : Head 1 b z r s u v w J) :
    ∃ A : ValuationSubring K, CharP (ResidueField A) 1009 ∧ Red A b 342 ∧ Red A z 407 ∧
      Red A r 254 ∧ Red A s 946 ∧ Red A u 964 ∧ Red A v 432 ∧ Red A w 216 ∧ Red A J 129 := by
  obtain ⟨hf,hl⟩ := g.eliminate
  obtain ⟨A,hA,hb⟩ := specialize hf
  have hz := next_red hb hl
  have hp : (1009 : ResidueField A) = 0 := CharP.cast_eq_zero _ 1009
  have hr : Red A r 254 := by
    refine (Red.lit A 7).solve (Red.lit A 4) ?_ ?_ ?_
    · rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 1009]; decide
    · linear_combination g.first
    · linear_combination hp
  have hs : Red A s 946 := by
    refine (((Red.lit A 3).mul hr).add ((Red.lit A 14).mul hb)).solve (Red.lit A 8) ?_ ?_ ?_
    · rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 1009]; decide
    · linear_combination g.second
    · linear_combination 2*hp
  have hu : Red A u 964 := by
    refine (((((Red.lit A 10).mul hb).mul hr).add ((Red.lit A 21).mul hz)).sub hs).solve
      (Red.lit A 12) ?_ ?_ ?_
    · rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 1009]; decide
    · linear_combination g.third
    · linear_combination -857*hp
  have hv : Red A v 432 := by
    refine (((((Red.lit A 6).mul hb).mul hs).add (((Red.lit A 17).mul hz).mul hr)).sub
      ((Red.lit A 5).mul hu)).solve (Red.lit A 16) ?_ ?_ ?_
    · rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 1009]; decide
    · linear_combination g.fourth
    · linear_combination -3654*hp
  have hw : Red A w 216 := by
    refine (((((Red.lit A 2).mul hb).mul hu).add (((Red.lit A 13).mul hz).mul hs)).sub
      ((Red.lit A 9).mul hv)).solve (Red.lit A 20) ?_ ?_ ?_
    · rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 1009]; decide
    · linear_combination g.fifth
    · linear_combination -5606*hp
  exact ⟨A,hA,hb,hz,hr,hs,hu,hv,hw,
    (hz.mul hw).transport g.last.symm (by linear_combination -87*hp)⟩

end J2.OneNinetySix
