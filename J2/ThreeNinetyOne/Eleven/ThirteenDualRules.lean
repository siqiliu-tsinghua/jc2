module

public import J2.ThreeNinetyOne.Eleven.ThirteenDualRows

/-! # Transport of pivot, translation and cross equations -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Seven
namespace Dual

variable {R S : Type*} [NatCast R] [Add R] [Sub R] [Mul R]
    [NatCast S] [Add S] [Sub S] [Mul S]
    {P Q : R → S → Prop} {r : ℕ → R} {s : ℕ → S}
    {a b v z : R} {A B V Z : S}

/-- A final factor can carry one inverse multiplier. -/
structure Pair (P Q : R → S → Prop) : Prop extends Rules P where
  weak {a : R} {A : S} : P a A → Q a A
  sub' {a b : R} {A B : S} : Q a A → Q b B → Q (a-b) (A-B)
  left {a b : R} {A B : S} : Q a A → P b B → Q (a*b) (A*B)
  right {a b : R} {A B : S} : P a A → Q b B → Q (a*b) (A*B)

theorem pair {ξ : Point K} (fr : Bound O ξ d) : Pair (Holds fr 0) (Holds fr 1) :=
  ⟨rules fr,fun h => h.weaken (by decide),fun h g => h.sub g,
    fun h g => h.mul g,fun h g => h.mul g⟩

theorem twice (T : Rules P) : Pair P P := ⟨T,id,T.sub,T.mul,T.mul⟩

section Linear
variable (T : Rules P) (hr : Match P 49 r s)

include T hr
open Twin

theorem third10 : Match P 10 (high3 r) (high3 s) := by
  intro i hi
  apply T.sum
  intro j hj
  exact T.mul (T.mul (T.sub (T.num (34+(i-j))) (T.num (6*j))) (hr j (by omega)))
    (T.sixth hr _ (by omega))

theorem translated (k : ℕ) : P (translate r k) (translate s k) := by
  apply T.sum
  intro j hj
  have hv := T.mul (T.num (Nat.choose j k)) (T.fourth hr j (by omega))
  dsimp only
  split_ifs
  · exact hv
  exact T.sub (T.num 0) hv

theorem portion_rule (hi : i < 2) : P (portion r i) (portion s i) := by
  apply T.sum
  intro j hj
  exact T.mul (T.mul (T.sub (T.num _) (T.num _)) (hr j (by omega))) (T.sixth hr _ (by omega))

theorem slope_rule (hv : P v V) (hi : i < 2) :
    P (Twin.slope r v i) (Twin.slope s V i) := by
  exact T.sub (T.num _) (T.mul (T.mul (T.num _) (T.num _)) (T.add
    (T.mul (T.num _) (hr _ (by omega)))
    (T.mul (T.mul (T.mul (T.num _) hv) (T.sub (T.num _) (T.num _))) (hr _ (by omega)))))

theorem divided_rule (hv : P v V) (hz : P z Z) (hi : i < 2) :
    P (divided r v z i) (divided s V Z i) := by
  have hu := T.num 1
  have hl := T.drift 0 (T.drift 1 hr hu hv) hu hv
  have hb : Match P 49 (force3 r ((1:ℕ):R) v z) (force3 s ((1:ℕ):S) V Z) := by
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

theorem upper_rule (hv : P v V) : P (upper r v) (upper s V) :=
  T.sub (T.mul (T.mul (T.num _) (portion_rule T hr (by decide))) (slope_rule T hr hv (by decide)))
    (T.mul (T.mul (T.num _) (portion_rule T hr (by decide))) (slope_rule T hr hv (by decide)))

theorem lower_rule (hv : P v V) (hz : P z Z) : P (lower r v z) (lower s V Z) :=
  T.sub (T.mul (divided_rule T hr hv hz (by decide)) (slope_rule T hr hv (by decide)))
    (T.mul (divided_rule T hr hv hz (by decide)) (slope_rule T hr hv (by decide)))

end Linear

namespace Pair
variable (T : Pair P Q) (hr : Match P 49 r s) (hv : P v V)
include T hr hv

theorem two (hz : P z Z) (ha : Q a A) (hi : i < 10) :
    Q (resp₂ r v z a i) (resp₂ s V Z A i) :=
  T.right (T.num _) (T.sub' (T.weak (T.mul (T.num _) (T.far2 hr i hi)))
    (T.left ha (T.second (by decide) hr (T.num _) hv hz _ (by omega))))

theorem three (hz : P z Z) (hb : Q b B) (hi : i < 10) :
    Q (resp₃ r v z b i) (resp₃ s V Z B i) :=
  T.right (T.num _) (T.sub' (T.weak (T.mul (T.num _) (third10 T.toRules hr i hi)))
    (T.left hb (T.third (by decide) hr (T.num _) hv hz _ (by omega))))

theorem pivots (hz : P z Z) (ha : Q a A) (hb : Q b B) (hi : i < 42) :
    Q (main r v z a b i) (main s V Z A B i) := by
  unfold main
  split
  · exact T.weak (T.fourth hr _ (by omega))
  split
  · exact T.weak (T.times (T.fourth hr) hr _ (by omega))
  split
  · exact T.two hr hv hz ha (by split <;> omega)
  exact T.three hr hv hz hb (by split <;> omega)

theorem residual (hz : P z Z) (ha : Q a A) (hb : Q b B) (hi : i < 10) :
    Q (rest r v z a b i) (rest s V Z A B i) := by
  unfold rest
  split
  · exact T.two hr hv hz ha (by omega)
  exact T.three hr hv hz hb (by split <;> omega)

theorem check (ha : Q a A) (hb : Q b B) (hi : i < 60) :
    Q (tests r v a b i) (tests s V A B i) := by
  simp only [tests]
  split
  · exact T.pivots hr hv (T.num _) ha hb (by omega)
  split
  · exact T.residual hr hv (T.num _) ha hb (by omega)
  split
  · exact T.weak (translated T.toRules hr _)
  split
  · exact T.left (by split <;> assumption) (T.mean hr (T.num _) hv (T.num _))
  split
  · exact T.sub' (T.weak (upper_rule T.toRules hr (T.num _)))
      (T.left hb (lower_rule T.toRules hr hv (T.num _)))
  exact T.weak (T.sub (upper_rule T.toRules hr (T.num _)) (upper_rule T.toRules hr (T.num _)))

end Pair

end Dual

end Thirteen

end J2.ThreeNinetyOne.Eleven
