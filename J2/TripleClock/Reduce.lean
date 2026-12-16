module

public import J2.TripleClock.Primitive

/-! # Reduction of the paired labels and the two differential identities -/

@[expose] public section
noncomputable section
namespace J2.TripleClock
open Polynomial Eightfold Eightfold.Mother

variable {K : Type*} [Field K] {F L R V H S T : K[X]} {a b c d e z w u k l j : K}
    {i n m : ℕ}
open Good IsLocalRing

variable {A : ValuationSubring K} {Z W U E : ResidueField A}
    {P Q B : Polynomial (ResidueField A)}

theorem reduce_label (h : label k) (A : ValuationSubring K) :
    ∃ U, Red A k U ∧ label U := by
  unfold label at h
  have he : Red A ((k-10)^2) (-243) := by
    rw [show (k-10)^2 = -243 by linear_combination h]
    simpa using (Red.nat A 243).neg
  obtain ⟨u,hu,hu'⟩ := he.root (by decide)
  refine ⟨u+10,?_,?_⟩
  · simpa using hu.add (Red.nat A 10)
  unfold label
  linear_combination hu'

theorem Match.reduce (h : Match z w k l L) (hz : Red A z Z) (hw : Red A w W)
    (ht : RedPoly A L P) : ∃ U E, Match Z W U E P := by
  obtain ⟨U,hu,hU⟩ := reduce_label h.first A
  obtain ⟨E,he,hE⟩ := reduce_label h.other A
  have ha := (hu.mul ((hz.mul (hz.sub hw)).pow 3)).mul ((ht.eval hz).pow 2)
  have hb := (hu.mul ((hw.mul (hw.sub hz)).pow 3)).mul ((ht.eval hw).pow 2)
  have hc := (he.mul ((hz.mul hw).pow 3)).mul ((ht.eval (Red.zero A)).pow 2)
  exact ⟨U,E,hU,hE,ha.eq hb h.pair,hb.eq hc h.third⟩

theorem Model.reduce (h : Model z w k l L R V) (hz : Red A z Z) (hw : Red A w W)
    (hl : RedPoly A L P) (hr : RedPoly A R Q) (hv : RedPoly A V B) :
    ∃ U E, Model Z W U E P Q B := by
  have hf : RedPoly A (cubic z w) (cubic Z W) :=
    ((RedPoly.var A).mul ((RedPoly.var A).sub hz.const)).mul ((RedPoly.var A).sub hw.const)
  obtain ⟨U,E,hm⟩ := h.angles.reduce hz hw hl
  obtain ⟨h₁,h₂⟩ := monic_red hl h.lm h.ld
  obtain ⟨h₃,h₄⟩ := monic_red hr h.rm h.rd
  obtain ⟨h₅,h₆⟩ := monic_red hv h.vm h.vd
  refine ⟨U,E,hm,h₁,h₂,h₃,h₄,h₅,h₆,?_,?_⟩
  · have he : RedPoly A (clockOp (cubic z w) L R) (clockOp (cubic Z W) P Q) :=
      (((((RedPoly.ofNat A 13).mul hf.deriv).mul hl).sub (hf.mul hl.deriv)).mul hr).sub
        (((RedPoly.ofNat A 3).mul (hf.mul hl)).mul hr.deriv)
    obtain ⟨a,ha⟩ := h.clock
    rw [ha] at he
    exact ⟨_,he.of_const.2⟩
  have ht : RedPoly A (aux (cubic z w) V) (aux (cubic Z W) B) :=
    (((RedPoly.ofNat A 13).mul hf.deriv).mul hv).sub (hf.mul hv.deriv)
  exact ht.eq ((RedPoly.ofNat A 17).mul (hr.pow 2)) h.equation

def NontrivialModel (z w : K) (L R V : K[X]) : Prop :=
  z = 0 → w = 0 → L = X^3 → R = X^12 → V = X^22 → False

theorem Model.specialize [IsAlgClosed K] (h : Model z w k l L R V) (hz : z ≠ 0)
    (A : ValuationSubring K) :
    ∃ (Z W U E : ResidueField A) (P Q B : Polynomial (ResidueField A)),
      Model Z W U E P Q B ∧ NontrivialModel Z W P Q B := by
  let f : Fin 3 → K[X] := ![L,R,V]
  let N : Fin 3 → ℕ := ![3,12,22]
  have hm (i : Fin 3) : (f i).Monic := by
    fin_cases i
    · exact h.lm
    · exact h.rm
    exact h.vm
  have hn (i : Fin 3) : (f i).natDegree = N i := by
    fin_cases i
    · exact h.ld
    · exact h.rd
    exact h.vd
  obtain ⟨d,Z,W,g,hd,hZ,hW,hg,hs⟩ := normalize A hz w f N hm hn
  obtain ⟨U,E,he⟩ := (h.scale_by hd).reduce hZ hW (hg 0) (hg 1) (hg 2)
  refine ⟨Z,W,U,E,g 0,g 1,g 2,he,?_⟩
  intro h₀ h₁ h₂ h₃ h₄
  apply hs h₀ h₁
  intro i
  fin_cases i
  · exact h₂
  · exact h₃
  exact h₄

end J2.TripleClock
