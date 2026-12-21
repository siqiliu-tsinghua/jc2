module

public import J2.ThreeNinetyOne.Eleven.ThirteenTwin

/-! # Compatibility of the divided equations with coefficient maps -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Septic
namespace Twin

section
variable {R S : Type*} [NatCast R] [Add R] [Sub R] [Mul R]
  [NatCast S] [Add S] [Sub S] [Mul S] {P : R → S → Prop} {r : ℕ → R} {s : ℕ → S}
  {v z b : R} {V Z B : S} (T : Rules P) (hr : Match P 55 r s)

include T hr

theorem portion_rule (hi : i < 2) : P (portion r i) (portion s i) := by
  apply T.sum
  intro j hj
  exact T.mul (T.mul (T.sub (T.num _) (T.num _)) (hr j (by omega))) (T.sixth hr _ (by omega))

theorem slope_rule (hv : P v V) (hi : i < 2) :
    P (slope r v i) (slope s V i) := by
  exact T.sub (T.num _) (T.mul (T.mul (T.num _) (T.num _)) (T.add
    (T.mul (T.num _) (hr _ (by omega)))
    (T.mul (T.mul (T.mul (T.num _) hv) (T.sub (T.num _) (T.num _))) (hr _ (by omega)))))

theorem divided_rule (hv : P v V) (hz : P z Z) (hi : i < 2) :
    P (divided r v z i) (divided s V Z i) := by
  have hu := T.num 1
  have hl := T.drift 0 (T.drift 1 hr hu hv) hu hv
  have hb : Match P 55 (force3 r ((1:ℕ):R) v z) (force3 s ((1:ℕ):S) V Z) := by
    intro i hi
    exact T.mul (T.num 6) (T.sub (T.sub (T.sub (T.sub (T.drift 0 hl hu hv i hi)
      (T.mul (T.mul (T.num 5) hu) (hl i hi))) (T.mul (T.mul (T.num 4) hv) (T.shift 1 hl i hi)))
      (T.mul (T.mul (T.mul (T.num 12) hu) hz) (T.shift 2 hr i hi)))
      (T.mul (T.mul (T.mul (T.mul (T.num 24) hv) hz) (T.sub (T.num i) (T.num 8)))
        (T.shift 3 hr i hi)))
  have hc := T.strip 6 31 0 (by decide) hr hb
  have hd := T.strip 6 31 1 (by decide) hr hc
  have he (j : ℕ) := T.mul (T.sub (T.num (1+j)) (T.num (6*i))) (hr (4+7*i-j) (by omega))
  exact T.sub (T.sub (T.sub (T.mul (T.mul (T.num _) (T.num _))
    (T.add (T.mul (T.sub (T.num _) (T.num _)) (hl _ (by omega)))
      (T.mul (T.mul (T.sub (T.num _) (T.num _)) hv) (hl _ (by omega)))))
    (T.mul (T.mul (T.num _) (hb 0 (by decide))) (he 0)))
    (T.mul (T.mul (T.num _) (hc 1 (by decide))) (he 1))) (T.mul (hd 2 (by decide)) (he 2))

theorem diff_rule (hv : P v V) (hz : P z Z) (hb : P b B) (hi : i < 2) :
    P (diff r v z b i) (diff s V Z B i) :=
  T.sub (T.mul (T.num _) (portion_rule T hr hi)) (T.mul hb (divided_rule T hr hv hz hi))

theorem cross_rule (hv : P v V) (hz : P z Z) (hb : P b B) :
    P (cross r v z b) (cross s V Z B) :=
  T.sub (T.mul (diff_rule T hr hv hz hb (by decide)) (slope_rule T hr hv (by decide)))
    (T.mul (diff_rule T hr hv hz hb (by decide)) (slope_rule T hr hv (by decide)))
end

end Twin

end Thirteen

end J2.ThreeNinetyOne.Eleven
