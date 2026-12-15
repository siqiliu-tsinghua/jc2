module

public import J2.OuterFour.Truncation
public import J2.Good.Family

/-! # Specialization of the base equations and three varying diagonals -/

@[expose] public section
noncomputable section
namespace J2.OuterFour
open Polynomial

open Variation

variable {K : Type*} [Field K] {f u v h : K[X]} {z J r a b c d k w p e t l : K}
variable {N M : K[X]}

open Good IsLocalRing

variable {O : ValuationSubring K}
    {F U V P Q : Polynomial (ResidueField O)}
    {z' t' k' r' a' b' c' d' w' : ResidueField O}

theorem double_red (hf : RedPoly O f F) :
    RedPoly O (expand K 2 f) (expand (ResidueField O) 2 F) := by
  rw [expand_eq_comp_X_pow,expand_eq_comp_X_pow]
  exact hf.comp ((RedPoly.var O).pow 2)

theorem read_top (hf : RedPoly O f F) (hz : Red O z z') (i : ℕ) :
    Red O (top z f i) (top z' F i) :=
  (((double_red hf).pow 3).comp ((RedPoly.var O).add hz.const)).coeff (12+i)

theorem read_first (hf : RedPoly O f F) (hu : RedPoly O u U) (hz : Red O z z') (i : ℕ) :
    Red O ((atRoot z (row f u 0 0 1)).coeff i) ((atRoot z' (row F U 0 0 1)).coeff i) :=
  ((((RedPoly.ofNat O 3).mul ((double_red hf).pow 2)).mul
    ((RedPoly.var O).mul (double_red hu))).comp ((RedPoly.var O).add hz.const)).coeff i

theorem read_second (hf : RedPoly O f F) (hu : RedPoly O u U) (hv : RedPoly O v V)
    (hz : Red O z z') (i : ℕ) : Red O (quad z f u v i) (quad z' F U V i) :=
  ((((RedPoly.ofNat O 3).mul (double_red hf)).mul
    ((((RedPoly.var O).mul (double_red hu)).pow 2).add (double_red hv))).comp
      ((RedPoly.var O).add hz.const)).coeff (6+i)

theorem Base.lift {S : ℕ → K} {T : ℕ → ResidueField O}
    (g : Base S r a c) (h : Base T r' a' c') (hs : ∀ i, Red O (S i) (T i))
    (h₁ : (144:ResidueField O)*T 0 ≠ 0) (h₂ : (126:ResidueField O)*T 0 ≠ 0)
    (h₃ : (108:ResidueField O)*T 0 ≠ 0) : Red O r r' ∧ Red O a a' ∧ Red O c c' := by
  have hr : Red O r r' :=
    (hs 1).solve ((Red.ofNat O 144).mul (hs 0)) h₁
      (by linear_combination -g.one) (by linear_combination -h.one)
  have ha : Red O a a' :=
    (((Red.ofNat O 2).mul (hs 2)).sub ((hr.mul (Red.ofNat O 159)).mul (hs 1))).solve
      ((Red.ofNat O 126).mul (hs 0)) h₂
      (by linear_combination -g.two) (by linear_combination -h.two)
  refine ⟨hr,ha,?_⟩
  exact (((Red.ofNat O 3).mul (hs 3)).sub (((hr.mul (Red.ofNat O 174)).mul (hs 2)).add
    ((ha.mul (Red.ofNat O 141)).mul (hs 1)))).solve ((Red.ofNat O 108).mul (hs 0)) h₃
    (by linear_combination -g.three) (by linear_combination -h.three)

theorem Contacts.transfer (g : Contacts z f u v r a b c d k w)
    (hf : RedPoly O f F) (hu : RedPoly O u U) (hv : RedPoly O v V)
    (hz : Red O z z') (hr : Red O r r') (ha : Red O a a') (hb : Red O b b')
    (hc : Red O c c') (hd : Red O d d') (hk : Red O k k') (hw : Red O w w')
    (hg : Base (top z' F) r' a' c') (hq : quartic w' = 0) :
    Contacts z' F U V r' a' b' c' d' k' w' := by
  have S := read_top hf hz
  have T (i : ℕ) : Red O (lin z f u i) (lin z' F U i) := read_first hf hu hz (9+i)
  have W := read_second hf hu hv hz
  refine ⟨hg,(read_first hf hu hz 8).eq (Red.zero O) g.small,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,hq⟩
  · exact (T 0).eq (((Red.ofNat O 3).mul (S 0)).mul hk) g.first.zero
  · exact (T 1).eq ((hr.mul (Red.ofNat O 105)).mul (T 0)) g.first.one
  · exact ((Red.ofNat O 2).mul (T 2)).eq
      ((((hr.mul (Red.ofNat O 120)).mul (T 1)).add ((ha.mul (Red.ofNat O 90)).mul (T 0))).add
        ((hb.mul (Red.ofNat O 12)).mul (S 0))) g.first.two
  · exact ((Red.ofNat O 3).mul (T 3)).eq
      ((((((hr.mul (Red.ofNat O 135)).mul (T 2)).add ((ha.mul (Red.ofNat O 105)).mul (T 1))).add
        ((hb.mul (Red.ofNat O 13)).mul (S 1))).add ((hc.mul (Red.ofNat O 75)).mul (T 0))).add
        ((hd.mul (Red.ofNat O 126)).mul (S 0))) g.first.three
  · exact (W 0).eq ((((Red.ofNat O 3).mul (S 0)).mul (hk.pow 2)).mul ((Red.one O).add hw))
      g.second.zero
  · exact (W 1).eq ((hr.mul (Red.ofNat O 66)).mul (W 0)) g.second.one
  · exact ((Red.ofNat O 2).mul (W 2)).eq
      ((((hr.mul (Red.ofNat O 81)).mul (W 1)).add ((ha.mul (Red.ofNat O 54)).mul (W 0))).add
        ((hb.mul (Red.ofNat O 9)).mul (T 0))) g.second.two
  exact ((Red.ofNat O 3).mul (W 3)).eq
    ((((((hr.mul (Red.ofNat O 96)).mul (W 2)).add ((ha.mul (Red.ofNat O 69)).mul (W 1))).add
      ((hb.mul (Red.ofNat O 10)).mul (T 1))).add ((hc.mul (Red.ofNat O 42)).mul (W 0))).add
      ((hd.mul (Red.ofNat O 93)).mul (T 0))) g.second.three

theorem Truncation.transfer (g : Truncation f u v N M t k r a b c d w)
    (hf : RedPoly O f F) (hu : RedPoly O u U) (hv : RedPoly O v V)
    (hn : RedPoly O N P) (hm : RedPoly O M Q)
    (ht : Red O t t') (hr : Red O r r') (ha : Red O a a') (hb : Red O b b')
    (hc : Red O c c') (hd : Red O d d') (hk : Red O k k') (hw : Red O w w')
    (hg : Base (top 1 F) r' a' c') (hq : quartic w' = 0) :
    Truncation F U V P Q t' k' r' a' b' c' d' w' := by
  have hX := RedPoly.var O
  refine ⟨hu.degree g.du,hv.degree g.dv,hn.degree g.dn,hm.degree g.dm,?_,?_,?_,
    g.test.transfer hf hu hv (Red.one O) hr ha hb hc hd hk hw hg hq⟩
  · exact ((hf.mul hn.deriv).sub (((RedPoly.ofNat O 3).mul hf.deriv).mul hn)).eq
      (hf.mul hu) g.one
  · exact ((hf.mul (hm.add (((RedPoly.ofNat O 2).mul hX).mul hm.deriv))).sub
      ((((RedPoly.ofNat O 7).mul hX).mul hf.deriv).mul hm)).eq
        (hf.mul (((RedPoly.ofNat O 4).mul hv).sub
          (((RedPoly.ofNat O 5).mul hX).mul (hu.pow 2)))) g.two
  exact (((((RedPoly.ofNat O 4).mul hX).mul hv).sub ((hX.pow 2).mul (hu.pow 2))).add
    ((((RedPoly.ofNat O 4).mul (ht.const.pow 2)).mul hf).mul ((hX.mul hf.deriv).sub hf))).degree
    g.dispersion

end J2.OuterFour
