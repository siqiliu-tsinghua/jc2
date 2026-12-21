module

public import J2.ThreeNinetyOne.Eleven.SingleBundle

/-! # Surviving digits for a second and a higher power -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Single

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Check.Box
namespace Wide

variable {σ : ℕ → K} {x : ℕ → ResidueField O} {gs : List (ℕ × ℕ)}

theorem tail_zero (hsml : ∀ i, Red O (σ i) 0) {i j k : ℕ}
    (hn : 0 < i ∨ 0 < j ∨ 0 < k) :
    Red O (σ 3^i*σ 2^j*σ 5^k) 0 := by
  have he := (((hsml 3).pow i).mul ((hsml 2).pow j)).mul ((hsml 5).pow k)
  rcases hn with hn|hn|hn <;> simpa only [zero_pow hn.ne',zero_mul,mul_zero] using he

theorem window (m : ℕ) (hsml : ∀ i, Red O (σ i) 0)
    (ht : Red O (d*σ 2^2) A) (hu : Red O (d*σ 5^m) B) :
    Window O σ d ⟨(10,12,1),120*m+1⟩
      ((List.range (120*m+1)).filter (fun i => i%120 < 21)) := by
  refine ⟨(List.nodup_range (n:=120*m+1)).filter _,?_,?_⟩
  · exact fun _ hi => List.mem_range.mp (List.mem_filter.mp hi).1
  intro i hi
  simp only [List.mem_filter,List.mem_range,decide_eq_true_eq] at hi
  simp only [Layout.label,eval_key,Nat.mod_one,Nat.div_one,pow_zero,mul_one]
  by_cases hs : 120*m+1 ≤ i
  · have he := tail_zero hsml (i:=i%10) (j:=i/10%12) (k:=i/10/12-m) (by omega)
    have hr := hu.mul he
    rw [mul_zero] at hr
    convert hr using 1
    have hb : σ 5^m*σ 5^(i/10/12-m) = σ 5^(i/10/12) := by
      rw [← pow_add,Nat.add_sub_cancel' (by omega)]
    rw [← hb]
    ring
  have he := tail_zero hsml (i:=i%10) (j:=i/10%12-2) (k:=i/10/12) (by omega)
  have hr := ht.mul he
  rw [mul_zero] at hr
  convert hr using 1
  have hb : σ 2^2*σ 2^(i/10%12-2) = σ 2^(i/10%12) := by
    rw [← pow_add,Nat.add_sub_cancel' (by omega)]
  rw [← hb]
  ring

end Wide

end Single

end J2.ThreeNinetyOne.Eleven
