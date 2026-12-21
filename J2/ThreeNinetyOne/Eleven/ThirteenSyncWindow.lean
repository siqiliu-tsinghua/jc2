module

public import J2.ThreeNinetyOne.Eleven.ThirteenSyncRules
public import J2.ThreeNinetyOne.Eleven.SingleWindow

/-! # The four products retained in the equal-velocity comparison -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Single Check.Packed
open J2.ThreeNinetyOne.Eleven.Single.Wide
namespace Sync

variable {σ : ℕ → K} {x : ℕ → ResidueField O}

def point (w q t : K) (i : ℕ) :=
  if i = 2 then w else if i = 3 then q else if i = 5 then t else 0

def errors (h : K[X]) (σ : ℕ → K) (z a b : K) (i : ℕ) : K :=
  if i = 0 then 7
  else if i = 1 then Check.value σ 4
  else if i = 2 then Check.value σ 25
  else if i = 3 then Check.value σ 10
  else if i = 4 then Check.value σ 15
  else if i = 5 then a
  else if i = 6 then b
  else if i = 7 then z
  else h.coeff (i-7)-Check.eval σ (named (terms (i-7)))

variable {w t : K}

theorem frame (hw : Red O w 0) (hq : Red O q 0) (ht : Red O t 0)
    (hr : ∀ i < 62, Red O (d*errors h (point w q t) z a b i) (x i)) :
    Scale O (point w q t) d 62 x generators := by
  refine ⟨by decide,?_,hr 0 (by decide),?_⟩
  · intro i
    unfold point
    split_ifs <;> first | exact hw | exact hq | exact ht | exact Red.zero O
  intro g hg
  simp only [generators,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl
  · exact ⟨by decide,hr 1 (by decide)⟩
  · exact ⟨by decide,hr 2 (by decide)⟩
  · exact ⟨by decide,hr 3 (by decide)⟩
  exact ⟨by decide,hr 4 (by decide)⟩

theorem products (fr : Scale O σ d 62 x generators) :
    Red O (d*σ 2^2) (x 1) ∧ Red O (d*σ 5^2) (x 2) ∧
    Red O (d*(σ 2*σ 5)) (x 3) ∧ Red O (d*(σ 3*σ 5)) (x 4) := by
  have he : Check.value σ 4 = σ 2^2 := by
    rw [show 4 = (2:ℕ)^2 by decide,Check.value_pow,Check.value_prime _ Nat.prime_two]
  have hf : Check.value σ 25 = σ 5^2 := by
    rw [show 25 = (5:ℕ)^2 by decide,Check.value_pow,Check.value_prime _ (by decide : Nat.Prime 5)]
  have hg : Check.value σ 10 = σ 2*σ 5 := by
    rw [show 10 = (2:ℕ)*5 by decide,Check.value_mul,Check.value_prime _ Nat.prime_two,
      Check.value_prime _ (by decide : Nat.Prime 5)]
  have hh : Check.value σ 15 = σ 3*σ 5 := by
    rw [show 15 = (3:ℕ)*5 by decide,Check.value_mul,Check.value_prime _ Nat.prime_three,
      Check.value_prime _ (by decide : Nat.Prime 5)]
  rw [← he,← hf,← hg,← hh]
  exact ⟨(fr.gen (4,1) (by decide)).2,(fr.gen (25,2) (by decide)).2,
    (fr.gen (10,3) (by decide)).2,(fr.gen (15,4) (by decide)).2⟩

theorem omitted (fr : Scale O σ d 62 x generators)
    (ho : 2 ≤ j ∧ (i ≠ 0 ∨ j ≠ 2 ∨ k ≠ 0) ∨
      2 ≤ k ∧ (i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 2) ∨ k = 1 ∧ 2 ≤ i+j) :
    Red O (d*(σ 3^i*σ 2^j*σ 5^k)) 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := products fr
  rcases ho with h|h|⟨rfl,h⟩
  · have hr := h₁.mul (tail_zero fr.small (i:=i) (j:=j-2) (k:=k) (by omega))
    rw [mul_zero] at hr
    convert hr using 1
    rw [show σ 2^j = σ 2^2*σ 2^(j-2) by rw [← pow_add,Nat.add_sub_cancel' h.1]]
    ring
  · have hr := h₂.mul (tail_zero fr.small (i:=i) (j:=j) (k:=k-2) (by omega))
    rw [mul_zero] at hr
    convert hr using 1
    rw [show σ 5^k = σ 5^2*σ 5^(k-2) by rw [← pow_add,Nat.add_sub_cancel' h.1]]
    ring
  by_cases hj : 0 < j
  · have hr := h₃.mul (tail_zero fr.small (i:=i) (j:=j-1) (k:=0) (by omega))
    rw [mul_zero] at hr
    convert hr using 1
    rw [show σ 2^j = σ 2*σ 2^(j-1) by rw [← pow_succ',Nat.sub_add_cancel hj]]
    ring
  have hr := h₄.mul (tail_zero fr.small (i:=i-1) (j:=j) (k:=0) (by omega))
  rw [mul_zero] at hr
  convert hr using 1
  rw [show σ 3^i = σ 3*σ 3^(i-1) by rw [← pow_succ',Nat.sub_add_cancel (by omega)]]
  ring

theorem window (fr : Scale O σ d 62 x generators) : Wide.Window O σ d layout kept := by
  refine ⟨(List.nodup_range (n:=193)).filter _,?_,?_⟩
  · exact fun _ hi => List.mem_range.mp (List.mem_filter.mp hi).1
  intro i hi
  simp only [kept,List.mem_filter,List.mem_range,decide_eq_true_eq] at hi
  simp only [layout,Layout.label,eval_key,Nat.mod_one,Nat.div_one,pow_zero,mul_one]
  exact omitted fr (by omega)

end Sync

end Thirteen

end J2.ThreeNinetyOne.Eleven
