module

public import J2.ThreeNinetyOne.Eleven.SingleEvenPair

/-! # Scaled errors at equal velocities for the double root shape -/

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

namespace EvenPair

variable {σ : ℕ → K} {x : ℕ → ResidueField O}

def point (h : K[X]) (u : K) (i : ℕ) :=
  if i = 2 then h.coeff 2-5*(u-1)^2-5*(u-1)^3
  else if i = 3 then h.coeff 7-6
  else if i = 5 then u-1 else 0

def errors (h : K[X]) (z : K) (σ : ℕ → K) (i : ℕ) :=
  if i = 0 then 7
  else if i = 1 then Check.value σ 4
  else if i = 2 then Check.value σ 3125
  else if i = 3 then Check.value σ 250
  else if i = 4 then 0
  else if i < 52 then h.coeff (i-3)-Check.eval σ (named (terms (i-3)))
  else z

theorem small (y : Normal O false h u 1 z) (hu : Red O u 1) (i : ℕ) :
    Red O (point h u i) 0 := by
  have hv : Red O (u-1) 0 := by simpa using hu.sub (Red.one O)
  unfold point
  split
  · have hr : Red O (h.coeff 2) 0 := by
      simpa only [(start _ false).h₂] using y.reduction 2 (by decide)
    simpa using (hr.sub ((Red.nat O 5).mul (hv.pow 2))).sub ((Red.nat O 5).mul (hv.pow 3))
  split
  · have hr : Red O (h.coeff 7) (sample false 7) := y.reduction 7 (by decide)
    simpa only [show sample false 7 = 6 by rfl,Int.cast_ofNat,Nat.cast_ofNat,sub_self] using
      hr.sub (Red.nat O 6)
  split
  · exact hv
  exact Red.zero O

theorem frame (y : Normal O false h u 1 z) (hu : Red O u 1)
    (hr : ∀ i < 53, Red O (d*errors h z (point h u) i) (x i)) :
    Scale O (point h u) d 53 x generators := by
  refine ⟨by decide,small y hu,hr 0 (by decide),?_⟩
  intro g hg
  simp only [generators,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl
  · exact ⟨by decide,hr 1 (by decide)⟩
  · exact ⟨by decide,hr 2 (by decide)⟩
  exact ⟨by decide,hr 3 (by decide)⟩

theorem square (fr : Scale O σ d 53 x generators) : Red O (d*σ 2^2) (x 1) := by
  have he : Check.value σ 4 = σ 2^2 := by
    rw [show 4 = (2:ℕ)^2 by decide,Check.value_pow,Check.value_prime _ (by decide : Nat.Prime 2)]
  rw [← he]
  exact (fr.gen (4,1) (by decide)).2

theorem fifth (fr : Scale O σ d 53 x generators) : Red O (d*σ 5^5) (x 2) := by
  have he : Check.value σ 3125 = σ 5^5 := by
    rw [show 3125 = (5:ℕ)^5 by decide,Check.value_pow,Check.value_prime _ (by decide : Nat.Prime 5)]
  rw [← he]
  exact (fr.gen (3125,2) (by decide)).2

theorem mixed (fr : Scale O σ d 53 x generators) : x 3 = 0 := by
  have hm : Red O (d*Check.value σ 250) (x 3) := (fr.gen (250,3) (by decide)).2
  rw [show 250 = 2*5^3 by decide,Check.value_mul,Check.value_pow,
    Check.value_prime _ (by decide : Nat.Prime 2),Check.value_prime _ (by decide : Nat.Prime 5)] at hm
  have ha := ((square fr).mul (fifth fr)).mul (fr.small 5)
  have hb := ((hm.pow 2).sub ha).of_eq_zero (by ring)
  rw [mul_zero,sub_zero] at hb
  by_contra h
  exact pow_ne_zero 2 h hb

theorem tail_zero (fr : Scale O σ d 53 x generators) {i j k : ℕ}
    (hn : 0 < i ∨ 0 < j ∨ 0 < k) :
    Red O (σ 3^i*σ 2^j*σ 5^k) 0 := by
  have he := (((fr.small 3).pow i).mul ((fr.small 2).pow j)).mul ((fr.small 5).pow k)
  rcases hn with hn|hn|hn <;> simpa only [zero_pow hn.ne',zero_mul,mul_zero] using he

theorem window (fr : Scale O σ d 53 x generators) : Wide.Window O σ d layout kept := by
  refine ⟨(List.nodup_range (n:=601)).filter _,?_,?_⟩
  · exact fun _ hi => List.mem_range.mp (List.mem_filter.mp hi).1
  intro i hi
  simp only [kept,List.mem_filter,List.mem_range,decide_eq_true_eq] at hi
  simp only [Layout.label,layout,eval_key,Nat.mod_one,Nat.div_one,pow_zero,mul_one]
  by_cases hs : 601 ≤ i
  · have he := tail_zero fr (i:=i%10) (j:=i/10%12) (k:=i/10/12-5) (by omega)
    have hr := (fifth fr).mul he
    rw [mul_zero] at hr
    convert hr using 1
    have hb : σ 5^5*σ 5^(i/10/12-5) = σ 5^(i/10/12) := by
      rw [← pow_add,Nat.add_sub_cancel' (by omega)]
    rw [← hb]
    ring
  have he := tail_zero fr (i:=i%10) (j:=i/10%12-2) (k:=i/10/12) (by omega)
  have hr := (square fr).mul he
  rw [mul_zero] at hr
  convert hr using 1
  have hb : σ 2^2*σ 2^(i/10%12-2) = σ 2^(i/10%12) := by
    rw [← pow_add,Nat.add_sub_cancel' (by omega)]
  rw [← hb]
  ring

theorem origin_seed : ∀ i : Fin 49, origin (named (terms i)) = sample false i := by
  decide +kernel

theorem fixes (h : K[X]) (u z : K) (hi : 65 ≤ i) (hi' : i < 69) (hn : i ≠ 67) :
    fixedIndex i < 53 ∧ errors h z (point h u) (fixedIndex i) = 0 := by
  interval_cases i <;> try contradiction
  all_goals
    norm_num [fixedIndex,errors,show terms 2 = [(0,0,0,2,5),(0,0,0,3,5),(0,1,0,0,1)] by rfl,
      show terms 7 = [(0,0,0,0,6),(1,0,0,0,1)] by rfl,named,Check.eval,eval_key,point]

theorem inputs (y : Normal O false h u 1 z) (fr : Scale O σ d 53 x generators)
    (hr : ∀ i < 53, Red O (d*errors h z σ i) (x i)) :
    Match (Wide.Tracks fr) 49 seed h.coeff := by
  intro i hi
  by_cases hl : 2 ≤ i
  · rw [seed,ite_eq_right (not_lt.mpr hl)]
    apply Wide.track fr (y.reduction i hi) (origin_seed ⟨i,hi⟩) (by omega)
    simpa only [errors,show 3+i ≠ 0 by omega,show 3+i ≠ 1 by omega,show 3+i ≠ 2 by omega,
      show 3+i ≠ 3 by omega,show 3+i ≠ 4 by omega,show 3+i < 52 by omega,↓reduceIte,
      Nat.add_sub_cancel_left] using hr (3+i) (by omega)
  rw [seed,ite_eq_left (by omega)]
  apply exact_input fr (origin_seed ⟨i,hi⟩)
  interval_cases i
  · rw [y.unit,show terms 0 = [(0,0,0,0,1)] by rfl]
    norm_num [named,Check.eval,eval_key]
  rw [y.first,show terms 1 = [(0,0,0,0,1)] by rfl]
  norm_num [named,Check.eval,eval_key]

theorem all [CharP (ResidueField O) 7] (y : Normal O false h u 1 z) (hz : Red O z 0)
    (fr : Scale O (point h u) d 53 x generators)
    (hr : ∀ i < 53, Red O (d*errors h z (point h u) i) (x i)) :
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
      simpa [errors,named,Check.eval] using hr 52 (by decide)
    have ha := preserve (Wide.rules fr) (inputs y fr hr) hv (Wide.num fr 1) hg i he
    simpa only [table,he,↓reduceIte,Nat.cast_one,y.rows i he] using ha
  rw [table,ite_eq_right he]
  by_cases hn : i = 67
  · subst i
    exact Wide.axis fr (by decide : 3 < 53) (mixed fr)
  obtain ⟨hl,hv⟩ := fixes h u z (by omega : 65 ≤ i) hi hn
  exact Wide.axis fr hl ((hr _ hl).of_eq_zero (by rw [hv,mul_zero]))

end EvenPair

end Single

end J2.ThreeNinetyOne.Eleven
