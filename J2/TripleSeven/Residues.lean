module

public import J2.TripleSeven.Place
public import J2.TwoSeven.Specialize

/-! # Reduction of all ordinary leading coefficients at the chosen places -/

@[expose] public section
noncomputable section
namespace J2.TripleSeven
open Good IsLocalRing

variable {K : Type*} [Field K] {A : ValuationSubring K} {b z u v w l m n J : K}

theorem next_red [CharP (ResidueField A) 73] (hb : Red A b 69)
    (he : slope b*z+intercept b = 0) : Red A z 40 := by
  have hp : (73 : ResidueField A) = 0 := CharP.cast_eq_zero _ 73
  have hs : Red A (slope b) 8 := by
    refine (((((Red.lit A 252105).neg.mul (hb.pow 2)).add ((Red.lit A 180075).mul hb)).sub
      (Red.lit A 30870))).transport rfl ?_
    linear_combination 16272296*hp
  have hi : Red A (intercept b) (intercept 69) :=
    (((((Red.lit A 84035).mul (hb.pow 3)).sub ((Red.lit A 77175).mul (hb.pow 2))).add
      ((Red.lit A 22932).mul hb)).sub (Red.lit A 2208))
  refine hi.neg.solve hs ?_ (eq_neg_of_add_eq_zero_left he) ?_
  · rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 73]; decide
  · unfold intercept
    linear_combination 373156220*hp

theorem Seven.residues [CharZero K] (g : Seven 1 b z u v w l m J) :
    ∃ A : ValuationSubring K, CharP (ResidueField A) 73 ∧ Red A b 69 ∧ Red A z 40 ∧ Red A u 33 ∧
      Red A v 31 ∧ Red A w 70 ∧ Red A l 2 ∧ Red A m 12 ∧ Red A J 11 := by
  obtain ⟨hf,hl⟩ := g.eliminate
  obtain ⟨A,hA,hb⟩ := Septic.place hf
  have hz := next_red hb hl
  have hp : (73 : ResidueField A) = 0 := CharP.cast_eq_zero _ 73
  have hu : Red A u 33 := by
    refine (Red.lit A 24).solve
      (Red.lit A 14) ?_ ?_ ?_
    · rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 73]; decide
    · linear_combination g.e1
    · linear_combination 6*hp
  have hv : Red A v 31 := by
    refine (((Red.lit A 10).mul hu).add ((Red.lit A 48).mul hb)).solve
      (Red.lit A 28) ?_ ?_ ?_
    · rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 73]; decide
    · linear_combination g.e2
    · linear_combination -38*hp
  have hw : Red A w 70 := by
    refine (((((Red.lit A 34).mul hb).mul hu).add ((Red.lit A 72).mul hz)).sub ((Red.lit A 4).mul hv)).solve
      (Red.lit A 42) ?_ ?_ ?_
    · rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 73]; decide
    · linear_combination g.e3
    · linear_combination -1058*hp
  have hl : Red A l 2 := by
    refine (((((Red.lit A 20).mul hb).mul hv).add (((Red.lit A 58).mul hz).mul hu)).sub ((Red.lit A 18).mul hw)).solve
      (Red.lit A 56) ?_ ?_ ?_
    · rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 73]; decide
    · linear_combination g.e4
    · linear_combination -1616*hp
  have hm : Red A m 12 := by
    refine (((((Red.lit A 6).mul hb).mul hw).add (((Red.lit A 44).mul hz).mul hv)).sub ((Red.lit A 32).mul hl)).solve
      (Red.lit A 70) ?_ ?_ ?_
    · rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 73]; decide
    · linear_combination g.e5
    · linear_combination -1132*hp
  refine ⟨A,hA,hb,hz,hu,hv,hw,hl,hm,?_⟩
  refine (((Red.lit A 2).mul hz).mul hm).transport ?_ ?_
  · linear_combination -g.e8
  · linear_combination -13*hp

theorem Five.residues [CharZero K] (g : Five 1 b u v w l m n J) :
    ∃ A : ValuationSubring K, CharP (ResidueField A) 73 ∧ Red A b 38 ∧ Red A u 32 ∧ Red A v 33 ∧
      Red A w 24 ∧ Red A l 47 ∧ Red A m 60 ∧ Red A n 26 ∧ Red A J 63 := by
  obtain ⟨A,hA,hb⟩ := Cubic.place g.eliminate
  have hp : (73 : ResidueField A) = 0 := CharP.cast_eq_zero _ 73
  have hu : Red A u 32 := by
    refine (Red.lit A 28).solve
      (Red.lit A 10) ?_ ?_ ?_
    · rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 73]; decide
    · linear_combination g.e1
    · linear_combination 4*hp
  have hv : Red A v 33 := by
    refine (((Red.lit A 18).mul hu).add ((Red.lit A 56).mul hb)).solve
      (Red.lit A 20) ?_ ?_ ?_
    · rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 73]; decide
    · linear_combination g.e2
    · linear_combination -28*hp
  have hw : Red A w 24 := by
    refine (((Red.lit A 8).mul hv).add (((Red.lit A 46).mul hb).mul hu)).solve
      (Red.lit A 30) ?_ ?_ ?_
    · rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 73]; decide
    · linear_combination g.e3
    · linear_combination -760*hp
  have hl : Red A l 47 := by
    refine ((((Red.lit A 36).mul hb).mul hv).sub ((Red.lit A 2).mul hw)).solve
      (Red.lit A 40) ?_ ?_ ?_
    · rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 73]; decide
    · linear_combination g.e4
    · linear_combination -592*hp
  have hm : Red A m 60 := by
    refine ((((Red.lit A 26).mul hb).mul hw).sub ((Red.lit A 12).mul hl)).solve
      (Red.lit A 50) ?_ ?_ ?_
    · rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 73]; decide
    · linear_combination g.e5
    · linear_combination -276*hp
  have hn : Red A n 26 := by
    refine ((((Red.lit A 16).mul hb).mul hl).sub ((Red.lit A 22).mul hm)).solve
      (Red.lit A 60) ?_ ?_ ?_
    · rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 73]; decide
    · linear_combination g.e6
    · linear_combination -352*hp
  refine ⟨A,hA,hb,hu,hv,hw,hl,hm,hn,?_⟩
  refine ((((Red.lit A 4).mul hb).mul hn).neg).transport ?_ ?_
  · linear_combination g.e8
  · linear_combination 55*hp

end J2.TripleSeven
