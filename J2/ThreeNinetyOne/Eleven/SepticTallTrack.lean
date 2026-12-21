module

public import J2.ThreeNinetyOne.Eleven.SepticTall
public import J2.ThreeNinetyOne.Eleven.SingleWindow

/-! # The scaled coefficients at the twenty-first power -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Single Check.Packed
open J2.ThreeNinetyOne.Eleven.Single.Wide
namespace Tall

variable {σ : ℕ → K} {x : ℕ → ResidueField O}

def point (h : K[X]) (i : ℕ) : K :=
  if i = 3 then h.coeff 14-1 else if i = 5 then h.coeff 1 else 0

def errors (h : K[X]) (σ : ℕ → K) (i : ℕ) : K :=
  if i = 0 then 7
  else if i = 1 then Check.value σ 6103515625
  else if i = 2 then Check.value σ 9
  else if i = 3 then Check.value σ 234375
  else if i < 52 then h.coeff (i-3)-Check.eval σ (named (terms (i-3)))
  else if i = 52 then high2 h.coeff 0 else high3 h.coeff 0

theorem small (hh : Match (Red O) 49 h.coeff (Septic.model (ResidueField O) true))
    (i : ℕ) : Red O (point h i) 0 := by
  unfold point
  split
  · have hr : Red O (h.coeff 14) 1 := by
      simpa [Septic.model,show Septic.sample true 14 = 1 from rfl] using hh 14 (by decide)
    simpa using hr.sub (Red.one O)
  split
  · simpa [Septic.model,show Septic.sample true 1 = 0 from rfl] using hh 1 (by decide)
  exact Red.zero O

theorem frame (hh : Match (Red O) 49 h.coeff (Septic.model (ResidueField O) true))
    (hr : ∀ i < 54, Red O (d*errors h (point h) i) (x i)) :
    Scale O (point h) d 54 x generators := by
  refine ⟨by decide,small hh,hr 0 (by decide),?_⟩
  intro g hg
  simp only [generators,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl
  · exact ⟨by decide,hr 1 (by decide)⟩
  · exact ⟨by decide,hr 2 (by decide)⟩
  exact ⟨by decide,hr 3 (by decide)⟩

theorem power14 (fr : Scale O σ d 54 x generators) : Red O (d*σ 5^14) (x 1) := by
  have he : Check.value σ 6103515625 = σ 5^14 := by
    rw [show 6103515625 = (5:ℕ)^14 by decide,Check.value_pow,
      Check.value_prime _ (by decide : Nat.Prime 5)]
  rw [← he]
  exact (fr.gen (6103515625,1) (by decide)).2

theorem square (fr : Scale O σ d 54 x generators) : Red O (d*σ 3^2) (x 2) := by
  have he : Check.value σ 9 = σ 3^2 := by
    rw [show 9 = (3:ℕ)^2 by decide,Check.value_pow,Check.value_prime _ Nat.prime_three]
  rw [← he]
  exact (fr.gen (9,2) (by decide)).2

theorem mixed (fr : Scale O σ d 54 x generators) (hn : x 1 = 0) : x 3 = 0 := by
  have hm : Red O (d*Check.value σ 234375) (x 3) := (fr.gen (234375,3) (by decide)).2
  rw [show 234375 = 3*5^7 by decide,Check.value_mul,Check.value_pow,
    Check.value_prime _ Nat.prime_three,Check.value_prime _ (by decide : Nat.Prime 5)] at hm
  have hb := (hm.pow 2).eq ((power14 fr).mul (square fr)) (by ring)
  rw [hn,zero_mul] at hb
  by_contra h
  exact pow_ne_zero 2 h hb

theorem window (fr : Scale O σ d 54 x generators) : Wide.Window O σ d layout kept := by
  refine ⟨(List.nodup_range (n:=141)).filter _,?_,?_⟩
  · exact fun _ hi => List.mem_range.mp (List.mem_filter.mp hi).1
  intro i hi
  simp only [kept,List.mem_filter,List.mem_range,decide_eq_true_eq] at hi
  simp only [layout,Layout.label,eval_key,Nat.mod_one,Nat.div_one,pow_zero,mul_one]
  by_cases hs : 141 ≤ i
  · have he := tail_zero fr.small (i:=i%10) (j:=0) (k:=i/10-14) (by omega)
    have hr := (power14 fr).mul he
    rw [pow_zero,mul_one,mul_zero] at hr
    convert hr using 1
    have hb : σ 5^14*σ 5^(i/10-14) = σ 5^(i/10) := by
      rw [← pow_add,Nat.add_sub_cancel' (by omega)]
    rw [← hb]
    ring
  have he := tail_zero fr.small (i:=i%10-2) (j:=0) (k:=i/10) (by omega)
  have hr := (square fr).mul he
  rw [pow_zero,mul_one,mul_zero] at hr
  convert hr using 1
  have hb : σ 3^2*σ 3^(i%10-2) = σ 3^(i%10) := by
    rw [← pow_add,Nat.add_sub_cancel' (by omega)]
  rw [← hb]
  ring

theorem origin_seed : ∀ i : Fin 49, origin (named (terms i)) = Septic.sample true i := by
  decide +kernel

theorem fixes (hh : h.coeff 7 = (lead true:K)) (hi : 66 ≤ i) (hi' : i < 69) :
    fixedIndex i < 54 ∧ errors h (point h) (fixedIndex i) = 0 := by
  interval_cases i <;>
    norm_num [fixedIndex,errors,show terms 1 = [(0,0,0,1,1)] by rfl,
      show terms 7 = [(0,0,0,0,6)] by rfl,show terms 14 = [(0,0,0,0,1),(1,0,0,0,1)] by rfl,
      named,Check.eval,eval_key,point,hh,lead]

theorem inputs (hh : Match (Red O) 49 h.coeff (Septic.model (ResidueField O) true))
    (h₀ : h.coeff 0 = 1) (fr : Scale O σ d 54 x generators)
    (hr : ∀ i < 54, Red O (d*errors h σ i) (x i)) :
    Match (Wide.Tracks fr) 49 seed h.coeff := by
  intro i hi
  by_cases hl : i = 0
  · subst i
    rw [seed,ite_eq_left rfl]
    apply exact_input fr (origin_seed ⟨0,by decide⟩)
    rw [h₀,show terms 0 = [(0,0,0,0,1)] by rfl]
    norm_num [named,Check.eval,eval_key]
  rw [seed,ite_eq_right hl]
  apply Wide.track fr (hh i hi) (origin_seed ⟨i,hi⟩) (by omega)
  simpa only [errors,show 3+i ≠ 0 by omega,show 3+i ≠ 1 by omega,show 3+i ≠ 2 by omega,
    show 3+i ≠ 3 by omega,show 3+i < 52 by omega,↓reduceIte,
    Nat.add_sub_cancel_left] using hr (3+i) (by omega)

end Tall

end Septic

end J2.ThreeNinetyOne.Eleven
