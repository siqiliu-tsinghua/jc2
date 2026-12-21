module

public import J2.ThreeNinetyOne.Eleven.ThirteenChordRules

/-! # The comparison scale retaining w cubed and all powers of q -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Single Check.Packed Check.LinearMod
open J2.ThreeNinetyOne.Eleven.Single.Wide
namespace Chord

variable {w t : K} {x : ℕ → ResidueField O} {σ : ℕ → K} {six : Bool}

def point (w q : K) (i : ℕ) := if i = 5 then w else if i = 3 then q else 0

def errors (six : Bool) (h : K[X]) (σ : ℕ → K) (z a b : K) (i : ℕ) : K :=
  if i = 0 then 7
  else if i = 1 then Check.value σ 125
  else if i = 2 then a
  else if i = 3 then b
  else if i = 4 then z
  else h.coeff (i-4)-Check.eval σ (named (terms six (i-4)))

theorem frame (hw : Red O w 0) (hq : Red O q 0)
    (hr : ∀ i < 59, Red O (d*errors six h (point w q) z a b i) (x i)) :
    Scale O (point w q) d 59 x generators := by
  refine ⟨by decide,?_,hr 0 (by decide),?_⟩
  · intro i
    unfold point
    split_ifs <;> first | exact hw | exact hq | exact Red.zero O
  intro g hg
  simp only [generators,List.mem_singleton] at hg
  subst g
  exact ⟨by decide,hr 1 (by decide)⟩

theorem window (fr : Scale O σ d 59 x generators) : Wide.Window O σ d layout kept := by
  refine ⟨List.nodup_range,fun _ hi => List.mem_range.mp hi,?_⟩
  intro i hi
  simp only [kept,List.mem_range] at hi
  simp only [layout,Layout.label,eval_key,Nat.mod_one,Nat.div_one,pow_zero,mul_one]
  have hf : Red O (d*Check.value σ 125) (x 1) := (fr.gen (125,1) (by decide)).2
  rw [show 125 = (5:ℕ)^3 by decide,Check.value_pow,
    Check.value_prime _ (by decide : Nat.Prime 5)] at hf
  have he := tail_zero fr.small (i:=i%8) (j:=0) (k:=i/8-3) (by omega)
  have hr := hf.mul he
  rw [pow_zero,mul_one,mul_zero] at hr
  convert hr using 1
  rw [show σ 5^(i/8) = σ 5^3*σ 5^(i/8-3) by
    rw [← pow_add,Nat.add_sub_cancel' (by omega)]]
  ring

theorem centers : ∀ six : Bool, ∀ i : Fin 55, origin (named (terms six i)) = entry i := by
  decide +kernel

theorem inputs (hh : Match (Red O) 55 h.coeff (shape (ResidueField O)))
    (h₀ : h.coeff 0 = 1) (fr : Scale O σ d 59 x generators)
    (hr : ∀ i < 59, Red O (d*errors six h σ z a b i) (x i)) :
    Match (Wide.Tracks fr) 55 (seed six) h.coeff := by
  intro i hi
  by_cases hi₀ : i = 0
  · subst i
    rw [seed,ite_eq_left rfl]
    apply exact_input fr (centers six ⟨0,by decide⟩)
    rw [h₀,show terms six 0 = [(0,0,0,0,1)] by cases six <;> rfl]
    norm_num [named,Check.eval,eval_key]
  rw [seed,ite_eq_right hi₀]
  apply Wide.track fr (hh i hi) (centers six ⟨i,hi⟩) (by omega)
  simpa only [errors,show 4+i ≠ 0 by omega,show 4+i ≠ 1 by omega,show 4+i ≠ 2 by omega,
    show 4+i ≠ 3 by omega,show 4+i ≠ 4 by omega,↓reduceIte,Nat.add_sub_cancel_left]
    using hr (4+i) (by omega)

theorem velocity (fr : Scale O (point w q) d 59 x generators) :
    Wide.Tracks fr speed w := by
  refine Wide.exact_input (t:=[(0,0,0,1,1)]) fr rfl ?_
  norm_num [named,Check.eval,eval_key,point]

theorem seventh (fr : Scale O (point w q) d 59 x generators) :
    Wide.Tracks fr shift q := by
  refine Wide.exact_input (t:=[(1,0,0,0,1)]) fr rfl ?_
  norm_num [named,Check.eval,eval_key,point]

theorem gap (fr : Scale O σ d 59 x generators) (hz : Red O z 0)
    (hi : i < 59) (hr : Red O (d*z) (x i)) :
    Wide.Tracks fr (variableAt i) z := by
  refine Wide.track (i:=i) (t:=[]) (a:=z) fr (by simpa using hz) rfl hi ?_
  simpa only [named,List.map_nil,Check.eval,sub_zero] using hr

theorem fixes (y : Sync.Base O h w z c e q t) (a b : K) (six : Bool)
    (hi : 54 ≤ i) (hi' : i < 56) :
    let j := if i = 54 then 5 else 11
    j < 59 ∧ errors six h (point w q) z a b j = 0 := by
  interval_cases i <;>
    norm_num [errors,show terms six 1 = [(0,0,0,0,5)] by cases six <;> rfl,
      show terms six 7 = [(0,0,0,0,5),(1,0,0,0,1)] by cases six <;> rfl,
      named,Check.eval,eval_key,point,y.first,y.seventh]

end Chord

end Thirteen

end J2.ThreeNinetyOne.Eleven
