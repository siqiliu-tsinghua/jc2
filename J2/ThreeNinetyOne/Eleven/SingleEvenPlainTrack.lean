module

public import J2.ThreeNinetyOne.Eleven.SingleEvenPlain
public import J2.ThreeNinetyOne.Eleven.SingleWindow

/-! # Scaled errors at equal velocities for the eleventh power -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Single

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Check.Packed
open J2.ThreeNinetyOne.Eleven.Single.Wide

namespace EvenPlain

variable {σ : ℕ → K} {x : ℕ → ResidueField O}

def point (h : K[X]) (u : K) (i : ℕ) :=
  if i = 2 then h.coeff 2-5*(u-1)^2-5*(u-1)^3-2*(u-1)^4
  else if i = 3 then h.coeff 7-2-2*(u-1)^2
  else if i = 5 then u-1 else 0

def errors (h : K[X]) (z : K) (σ : ℕ → K) (i : ℕ) :=
  if i = 0 then 7
  else if i = 1 then Check.value σ 4
  else if i = 2 then Check.value σ 9375
  else if i = 3 then Check.value σ 390625
  else if i = 4 then Check.value σ 6250
  else if i = 5 then Check.value σ 3750
  else if i < 53 then h.coeff (i-4)-Check.eval σ (named (terms (i-4)))
  else z

theorem small (y : Normal O true h u 1 z) (hu : Red O u 1) (i : ℕ) :
    Red O (point h u i) 0 := by
  have hv : Red O (u-1) 0 := by simpa using hu.sub (Red.one O)
  unfold point
  split
  · have hr : Red O (h.coeff 2) 0 := by
      simpa only [(start _ true).h₂] using y.reduction 2 (by decide)
    simpa using ((hr.sub ((Red.nat O 5).mul (hv.pow 2))).sub
      ((Red.nat O 5).mul (hv.pow 3))).sub ((Red.nat O 2).mul (hv.pow 4))
  split
  · have hr : Red O (h.coeff 7) (sample true 7) := y.reduction 7 (by decide)
    simpa [show sample true 7 = 2 by rfl] using
      (hr.sub (Red.nat O 2)).sub ((Red.nat O 2).mul (hv.pow 2))
  split
  · exact hv
  exact Red.zero O

theorem frame (y : Normal O true h u 1 z) (hu : Red O u 1)
    (hr : ∀ i < 54, Red O (d*errors h z (point h u) i) (x i)) :
    Scale O (point h u) d 54 x generators := by
  refine ⟨by decide,small y hu,hr 0 (by decide),?_⟩
  intro g hg
  simp only [generators,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide,hr 1 (by decide)⟩
  · exact ⟨by decide,hr 2 (by decide)⟩
  · exact ⟨by decide,hr 3 (by decide)⟩
  · exact ⟨by decide,hr 4 (by decide)⟩
  exact ⟨by decide,hr 5 (by decide)⟩

theorem square (fr : Scale O σ d 54 x generators) : Red O (d*σ 2^2) (x 1) := by
  have he : Check.value σ 4 = σ 2^2 := by
    rw [show 4 = (2:ℕ)^2 by decide,Check.value_pow,Check.value_prime _ (by decide : Nat.Prime 2)]
  rw [← he]
  exact (fr.gen (4,1) (by decide)).2

theorem eighth (fr : Scale O σ d 54 x generators) : Red O (d*σ 5^8) (x 3) := by
  have he : Check.value σ 390625 = σ 5^8 := by
    rw [show 390625 = (5:ℕ)^8 by decide,Check.value_pow,Check.value_prime _ (by decide : Nat.Prime 5)]
  rw [← he]
  exact (fr.gen (390625,3) (by decide)).2

theorem mixed (fr : Scale O σ d 54 x generators) : x 4 = 0 := by
  have hm : Red O (d*Check.value σ 6250) (x 4) := (fr.gen (6250,4) (by decide)).2
  rw [show 6250 = 2*5^5 by decide,Check.value_mul,Check.value_pow,
    Check.value_prime _ (by decide : Nat.Prime 2),Check.value_prime _ (by decide : Nat.Prime 5)] at hm
  have ha := ((square fr).mul (eighth fr)).mul ((fr.small 5).pow 2)
  have hb := ((hm.pow 2).sub ha).of_eq_zero (by ring)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at hb
  by_contra h
  exact pow_ne_zero 2 h hb

theorem mixed_y (fr : Scale O σ d 54 x generators) : x 5 = 0 := by
  have hm : Red O (d*Check.value σ 3750) (x 5) := (fr.gen (3750,5) (by decide)).2
  have hy : Red O (d*Check.value σ 9375) (x 2) := (fr.gen (9375,2) (by decide)).2
  rw [show 3750 = 2*3*5^4 by decide,Check.value_mul,Check.value_mul,Check.value_pow,
    Check.value_prime _ (by decide : Nat.Prime 2),Check.value_prime _ (by decide : Nat.Prime 3),
    Check.value_prime _ (by decide : Nat.Prime 5)] at hm
  rw [show 9375 = 3*5^5 by decide,Check.value_mul,Check.value_pow,
    Check.value_prime _ (by decide : Nat.Prime 3),Check.value_prime _ (by decide : Nat.Prime 5)] at hy
  have ha := (((square fr).mul hy).mul (fr.small 3)).mul ((fr.small 5).pow 3)
  have hb := ((hm.pow 2).sub ha).of_eq_zero (by ring)
  rw [mul_zero,zero_mul,sub_zero] at hb
  by_contra h
  exact pow_ne_zero 2 h hb

theorem window (fr : Scale O σ d 54 x generators) : Wide.Window O σ d layout kept :=
  Wide.window 8 fr.small (square fr) (eighth fr)

theorem origin_seed : ∀ i : Fin 49, origin (named (terms i)) = sample true i := by
  decide +kernel

theorem fixes (h : K[X]) (u z : K) (hi : 65 ≤ i) (hi' : i < 67) :
    fixedIndex i < 54 ∧ errors h z (point h u) (fixedIndex i) = 0 := by
  interval_cases i <;>
    norm_num [fixedIndex,errors,show terms 2 = [(0,0,0,2,5),(0,0,0,3,5),(0,0,0,4,2),(0,1,0,0,1)] by rfl,
      show terms 7 = [(0,0,0,0,2),(1,0,0,0,1),(0,0,0,2,2)] by rfl,named,Check.eval,eval_key,point]

theorem inputs (y : Normal O true h u 1 z) (fr : Scale O σ d 54 x generators)
    (hr : ∀ i < 54, Red O (d*errors h z σ i) (x i)) :
    Match (Wide.Tracks fr) 49 seed h.coeff := by
  intro i hi
  by_cases hl : 2 ≤ i
  · rw [seed,ite_eq_right (not_lt.mpr hl)]
    apply Wide.track fr (y.reduction i hi) (origin_seed ⟨i,hi⟩) (by omega)
    simpa only [errors,show 4+i ≠ 0 by omega,show 4+i ≠ 1 by omega,show 4+i ≠ 2 by omega,
      show 4+i ≠ 3 by omega,show 4+i ≠ 4 by omega,show 4+i ≠ 5 by omega,
      show 4+i < 53 by omega,↓reduceIte,
      Nat.add_sub_cancel_left] using hr (4+i) (by omega)
  rw [seed,ite_eq_left (by omega)]
  apply exact_input fr (origin_seed ⟨i,hi⟩)
  interval_cases i
  · rw [y.unit,show terms 0 = [(0,0,0,0,1)] by rfl]
    norm_num [named,Check.eval,eval_key]
  rw [y.first,show terms 1 = [(0,0,0,0,1)] by rfl]
  norm_num [named,Check.eval,eval_key]

theorem all [CharP (ResidueField O) 7] (y : Normal O true h u 1 z) (hz : Red O z 0)
    (fr : Scale O (point h u) d 54 x generators)
    (hr : ∀ i < 54, Red O (d*errors h z (point h u) i) (x i)) :
    ∀ i < 69, Wide.Tracks fr (table i) 0 := by
  intro i hi
  by_cases he : i < 65
  · have hv : Wide.Tracks fr vel u := by
      unfold vel
      refine exact_input fr ?_ ?_
      · rfl
      norm_num [named,Check.eval,eval_key,point]
    have hg : Wide.Tracks fr gap z := by
      unfold gap
      refine Wide.track fr ?_ ?_ ?_ ?_
      · simpa using hz
      · rfl
      · decide
      simpa [errors,named,Check.eval] using hr 53 (by decide)
    have ha := preserve (Wide.rules fr) (inputs y fr hr) hv (Wide.num fr 1) hg i he
    simpa only [table,he,↓reduceIte,Nat.cast_one,y.rows i he] using ha
  rw [table,ite_eq_right he]
  by_cases hn : i = 67
  · subst i
    exact Wide.axis fr (by decide : 4 < 54) (mixed fr)
  by_cases hn' : i = 68
  · subst i
    exact Wide.axis fr (by decide : 5 < 54) (mixed_y fr)
  obtain ⟨hl,hv⟩ := fixes h u z (by omega : 65 ≤ i) (by omega)
  exact Wide.axis fr hl ((hr _ hl).of_eq_zero (by rw [hv,mul_zero]))

end EvenPlain

end Single

end J2.ThreeNinetyOne.Eleven
