module

public import J2.ThreeNinetyOne.Eleven.ThirteenSyncWindow

/-! # Recovering the input coordinates and the vanishing rows -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic Tangent Single Check.Packed Check.LinearMod
open J2.ThreeNinetyOne.Eleven.Single.Wide
namespace Sync

variable {σ : ℕ → K} {x : ℕ → ResidueField O} {w t : K}

structure Base (O : ValuationSubring K) (h : K[X]) (w z c e q t : K) : Prop where
  sys : Simultaneous h (1+w) z c e
  root : Match (Red O) 55 h.coeff (shape (ResidueField O))
  first : h.coeff 1 = 5
  third : h.coeff 3 = 3+2*w+t
  seventh : h.coeff 7 = 5+q
  rw₀ : Red O w 0
  rz : Red O z 0
  rq : Red O q 0
  rt : Red O t 0

theorem centers : ∀ i : Fin 55, origin (named (terms i)) = entry i := by
  decide +kernel

theorem inputs (hh : Match (Red O) 55 h.coeff (shape (ResidueField O)))
    (h₀ : h.coeff 0 = 1) (fr : Scale O σ d 62 x generators)
    (hr : ∀ i < 62, Red O (d*errors h σ z a b i) (x i)) :
    Match (Wide.Tracks fr) 55 seed h.coeff := by
  intro i hi
  by_cases hi₀ : i = 0
  · subst i
    rw [seed,ite_eq_left rfl]
    apply exact_input fr (centers ⟨0,by decide⟩)
    rw [h₀,show terms 0 = [(0,0,0,0,1)] by rfl]
    norm_num [named,Check.eval,eval_key]
  rw [seed,ite_eq_right hi₀]
  apply Wide.track fr (hh i hi) (centers ⟨i,hi⟩) (by omega)
  simpa only [errors,show 7+i ≠ 0 by omega,show 7+i ≠ 1 by omega,show 7+i ≠ 2 by omega,
    show 7+i ≠ 3 by omega,show 7+i ≠ 4 by omega,show 7+i ≠ 5 by omega,
    show 7+i ≠ 6 by omega,show 7+i ≠ 7 by omega,↓reduceIte,Nat.add_sub_cancel_left]
    using hr (7+i) (by omega)

theorem velocity (fr : Scale O (point w q t) d 62 x generators) :
    Wide.Tracks fr speed (1+w) := by
  refine Wide.exact_input (t:=[(0,0,0,0,1),(0,1,0,0,1)]) fr rfl ?_
  norm_num [named,Check.eval,eval_key,point]

theorem variation (fr : Scale O (point w q t) d 62 x generators) :
    Wide.Tracks fr tangent t := by
  refine Wide.exact_input (t:=[(0,0,0,1,1)]) fr rfl ?_
  norm_num [named,Check.eval,eval_key,point]

theorem difference (fr : Scale O σ d 62 x generators) (hz : Red O z 0)
    (hr : ∀ i < 62, Red O (d*errors h σ z a b i) (x i)) :
    Wide.Tracks fr square z := by
  refine Wide.track (i:=7) (t:=[]) (a:=z) fr (by simpa using hz) rfl (by decide) ?_
  simpa only [named,List.map_nil,Check.eval,sub_zero] using
    (show Red O (d*z) (x 7) from hr 7 (by decide))

variable (y : Base O h w z c e q t)

include y in
theorem fixes (a b : K) (hi : 54 ≤ i) (hi' : i < 57) :
    fixedIndex i < 62 ∧ errors h (point w q t) z a b (fixedIndex i) = 0 := by
  interval_cases i <;>
    norm_num [fixedIndex,errors,show terms 1 = [(0,0,0,0,5)] by rfl,
      show terms 3 = [(0,0,0,0,3),(0,1,0,0,2),(0,0,0,1,1)] by rfl,
      show terms 7 = [(0,0,0,0,5),(1,0,0,0,1)] by rfl,
      named,Check.eval,eval_key,point,y.first,y.third,y.seventh]
  ring

variable [CharP (ResidueField O) 7]

include y in
theorem track_eqs (fr : Scale O (point w q t) d 62 x generators)
    (hr : ∀ i < 62, Red O (d*errors h (point w q t) z a b i) (x i)) :
    ∀ i < 57, Wide.Tracks fr (table i) 0 := by
  intro i hi
  have hh := inputs y.root y.sys.one fr hr
  have T := Wide.rules (L:=layout) fr
  unfold table
  split
  · have he := T.fourth hh (23+i) (by omega)
    rw [pow4_eq,y.sys.fourth _ (by omega) (by omega)] at he
    exact he
  split
  · have he := T.times (T.fourth hh) hh (28+(i-32)) (by omega)
    rw [pow4_eq,conv_eq,← pow_succ,y.sys.fifth _ (by omega) (by omega)] at he
    exact he
  split
  · have he := T.mean (r:=seed) (s:=h.coeff) (fun j hj => hh j (by omega)) (T.num 1) (velocity fr)
      (difference fr y.rz hr)
    norm_num only [Nat.cast_one] at he
    rw [y.sys.mean] at he
    exact he
  obtain ⟨hl,he⟩ := fixes y a b (by omega : 54 ≤ i) hi
  exact Wide.axis fr hl ((hr _ hl).of_eq_zero (by rw [he,mul_zero]))

end Sync

end Thirteen

end J2.ThreeNinetyOne.Eleven
