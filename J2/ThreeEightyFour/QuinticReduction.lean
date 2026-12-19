module

public import J2.ThreeEightyFour.QuinticResize

/-! # Reduction of the truncated powers and linearized bracket -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Polynomial Residue Poles Cluster CommonRow Good IsLocalRing

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f G : K[X]} {i : ℕ}

omit [IsAlgClosed K] [CharZero K]
variable {t u p q r s : K[X]} {n : ℕ} {a d : K}

variable {A : ValuationSubring K}
    {F G' T U P Q R S : Polynomial (ResidueField A)}

theorem red_agree (hp : RedPoly A p P) (hq : RedPoly A q Q) (h : GD.Agree n p q) :
    GD.Agree n P Q :=
  GD.Agree.of_coeff fun i hi => (hp.coeff i).eq (hq.coeff i) (h.coeff hi)

theorem Profile.reduce (h : Profile f G t u)
    (hf : RedPoly A f F) (hg : RedPoly A G G') (ht : RedPoly A t T) (hu : RedPoly A u U)
    (hn : F ≠ 1 ∨ G' ≠ 1 ∨ T ≠ 1 ∨ U ≠ 1) : Profile F G' T U := by
  have hs {p : K[X]} {P : Polynomial (ResidueField A)} (hp : RedPoly A p P)
      (he : ∀ j, ¬ 3 ∣ j → p.coeff j = 0) (j : ℕ) (hj : ¬ 3 ∣ j) : P.coeff j = 0 :=
    (hp.coeff j).eq (Red.zero A) (he j hj)
  exact ⟨hf.degree h.df,hg.degree h.dg,ht.degree h.dt,hu.degree h.du,
    (hf.coeff 0).eq (Red.one A) h.f0,(hg.coeff 0).eq (Red.one A) h.g0,
    (ht.coeff 0).eq (Red.one A) h.t0,(hu.coeff 0).eq (Red.one A) h.u0,
    hs hf h.fs,hs hg h.gs,hs ht h.ts,hs hu h.us,
    red_agree (hg.pow 5) (hf.pow 6) h.pair,red_agree (ht.pow 5) hf h.first,
    red_agree (hu.pow 5) (hf.pow 2) h.second,hn⟩

theorem red_shift (hp : RedPoly A p P) (m : ℕ) :
    RedPoly A (shifted m p) (shifted m P) :=
  ((RedPoly.var A).mul hp.deriv).sub ((RedPoly.nat A m).mul hp)

theorem red_variation (n : ℕ) (hf : RedPoly A f F) (hg : RedPoly A G G')
    (hp : RedPoly A p P) (hq : RedPoly A q Q) :
    RedPoly A (variation n f G p q) (variation n F G' P Q) :=
  (((red_shift hf 15).mul (((RedPoly.ofNat A 6).sub (RedPoly.nat A n)).mul hq)).add
    ((red_shift hp 15).mul ((RedPoly.ofNat A 6).mul hg))).sub
      ((((RedPoly.ofNat A 5).mul hf).mul (red_shift hq 18)).add
        ((((RedPoly.ofNat A 5).sub (RedPoly.nat A n)).mul hp).mul (red_shift hg 18)))

theorem Layer.reduce (h : Layer n f G t u p q r s)
    (hf : RedPoly A f F) (hg : RedPoly A G G') (ht : RedPoly A t T) (hu : RedPoly A u U)
    (hp : RedPoly A p P) (hq : RedPoly A q Q) (hr : RedPoly A r R) (hs : RedPoly A s S)
    (hn : P ≠ 0 ∨ Q ≠ 0 ∨ R ≠ 0 ∨ S ≠ 0) : Layer n F G' T U P Q R S := by
  have hb {i : ℕ} {p : K[X]} {P : Polynomial (ResidueField A)}
      (hp : RedPoly A p P) (he : Range i n p) : Range i n P :=
    fun j hj => he j fun hz => hj ((hp.coeff j).eq (Red.zero A) hz)
  have hz : RedPoly A 0 0 := ⟨0,Polynomial.map_zero _,Polynomial.map_zero _⟩
  exact ⟨hb hp h.sp,hb hq h.sq,hr.degree h.dr,hs.degree h.ds,
    fun he => (hp.coeff 15).eq (Red.zero A) (h.cleanP he),
    fun he => (hq.coeff 3).eq (Red.zero A) (h.cleanQ he),
    (red_variation n hf hg hp hq).eq hz h.jac,
    red_agree hp (((RedPoly.ofNat A 5).mul (ht.pow 4)).mul hr) h.first,
    red_agree (((RedPoly.ofNat A 2).mul hf).mul hp)
      (((RedPoly.ofNat A 5).mul (hu.pow 4)).mul hs) h.second,hn⟩

end J2.ThreeEightyFour.Quintic
