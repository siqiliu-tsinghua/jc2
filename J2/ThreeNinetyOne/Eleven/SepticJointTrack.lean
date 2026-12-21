module

public import J2.ThreeNinetyOne.Eleven.SepticJointData
import J2.ThreeNinetyOne.Eleven.SingleWindow

/-! # Scaled errors and the two windows for the joint variation -/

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
namespace Slice

variable {σ : ℕ → K} {x : ℕ → ResidueField O}

def point (p q v z : K) (i : ℕ) : K :=
  if i = 3 then q else if i = 5 then p else if i = 2 then v else if i = 11 then z else 0

def errors (h : K[X]) (σ : ℕ → K) (i : ℕ) : K :=
  if i = 0 then 7
  else if i = 1 then Check.value σ 6103515625
  else if i = 2 then Check.value σ 9
  else if i = 3 then Check.value σ 234375
  else h.coeff (i-3)-Check.eval σ (named (terms (i-3)))

theorem small (hp : Red O p 0) (hq : Red O q 0) (hv : Red O v 0) (hz : Red O z 0)
    (i : ℕ) : Red O (point p q v z i) 0 := by
  unfold point
  split_ifs <;> first | exact hp | exact hq | exact hv | exact hz | exact Red.zero O

theorem frame (hp : Red O p 0) (hq : Red O q 0) (hv : Red O v 0) (hz : Red O z 0)
    (hr : ∀ i < 58, Red O (d*errors h (point p q v z) i) (x i)) :
    Scale O (point p q v z) d 58 x generators := by
  refine ⟨by decide,small hp hq hv hz,hr 0 (by decide),?_⟩
  intro g hg
  simp only [generators,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl
  · exact ⟨by decide,hr 1 (by decide)⟩
  · exact ⟨by decide,hr 2 (by decide)⟩
  exact ⟨by decide,hr 3 (by decide)⟩

theorem power14 (fr : Scale O σ d 58 x generators) : Red O (d*σ 5^14) (x 1) := by
  have he : Check.value σ 6103515625 = σ 5^14 := by
    rw [show 6103515625 = (5:ℕ)^14 by decide,Check.value_pow,
      Check.value_prime _ (by decide : Nat.Prime 5)]
  rw [← he]
  exact (fr.gen (6103515625,1) (by decide)).2

theorem square (fr : Scale O σ d 58 x generators) : Red O (d*σ 3^2) (x 2) := by
  have he : Check.value σ 9 = σ 3^2 := by
    rw [show 9 = (3:ℕ)^2 by decide,Check.value_pow,Check.value_prime _ Nat.prime_three]
  rw [← he]
  exact (fr.gen (9,2) (by decide)).2

theorem window (fr : Scale O σ d 58 x generators) : Wide.Window O σ d layout kept := by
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

theorem tail (hsml : ∀ i, Red O (σ i) 0) {i j k m : ℕ}
    (hn : 0 < i ∨ 0 < j ∨ 0 < k ∨ 0 < m) :
    Red O (σ 3^i*σ 2^j*σ 11^k*σ 5^m) 0 := by
  have he := ((((hsml 3).pow i).mul ((hsml 2).pow j)).mul ((hsml 11).pow k)).mul ((hsml 5).pow m)
  rcases hn with hn|hn|hn|hn <;> simpa only [zero_pow hn.ne',zero_mul,mul_zero] using he

theorem small_window (fr : Scale O σ d 58 x generators) :
    Wide.Window O σ d short shortKept := by
  refine ⟨List.nodup_range,fun _ hi => List.mem_range.mp hi,?_⟩
  intro i hi
  simp only [shortKept,List.mem_range] at hi
  simp only [short,Layout.label,eval_key]
  have he := tail fr.small (i:=i%2) (j:=i/2%4) (k:=i/2/4%2) (m:=i/2/4/2-14) (by omega)
  have hr := (power14 fr).mul he
  rw [mul_zero] at hr
  convert hr using 1
  have hb : σ 5^14*σ 5^(i/2/4/2-14) = σ 5^(i/2/4/2) := by
    rw [← pow_add,Nat.add_sub_cancel' (by omega)]
  rw [← hb]
  ring

theorem origin_seed : ∀ i : Fin 55, origin (named (terms i)) = Joint.entry true i := by
  decide +kernel

theorem fixes (h₁ : h.coeff 1 = 2*p) (h₇ : h.coeff 7 = (lead true:K))
    (h₁₄ : h.coeff 14 = 1+q) (hi : 53 ≤ i) (hi' : i < 56) :
    fixedIndex i < 58 ∧ errors h (point p q v z) (fixedIndex i) = 0 := by
  interval_cases i <;>
    norm_num [fixedIndex,errors,show terms 1 = [(0,0,0,1,2)] by rfl,
      show terms 7 = [(0,0,0,0,6)] by rfl,show terms 14 = [(0,0,0,0,1),(1,0,0,0,1)] by rfl,
      named,Check.eval,eval_key,point,h₁,h₇,h₁₄,lead]

theorem inputs (L : Layout) (hh : Match (Red O) 55 h.coeff (Joint.shape (ResidueField O) true))
    (h₀ : h.coeff 0 = 1) (fr : Scale O σ d 58 x generators)
    (hr : ∀ i < 58, Red O (d*errors h σ i) (x i)) :
    Match (Wide.Tracks fr) 55 (seed L) h.coeff := by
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
    show 3+i ≠ 3 by omega,↓reduceIte,
    Nat.add_sub_cancel_left] using hr (3+i) (by omega)

end Slice

end Septic

end J2.ThreeNinetyOne.Eleven
