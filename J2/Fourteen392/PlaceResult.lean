module

public import J2.Fourteen392.PlacePowers
public import J2.Check.Horner

/-! # 用一个坐标描述近组三次多项式

取一次项系数 b 作为参数。它满足一个 81 次首一方程，二次项和常数项
都是 b 的多项式。一次式分支则只需保留常数项的六次方程。
-/

@[expose] public section
noncomputable section
namespace J2.Fourteen392.Place
open Polynomial Check

variable {K : Type*} [Field K] [CharP K 29] {σ : ℕ → K} {L : K[X]}
    {ps : List Check.Sum} {l : List ℤ} {m n : ℕ} {r : Combo}

def oneP : List ℤ := [21,18,10,14,24,3]

def threeP : List ℤ := [2,17,23,9,15,3,0,5,24,27,13,1,20,0,16,6,15,19,13,6,1,28,11,21,18,17,7,26,19,5,27,7,26,22,19,4,1,18,24,7,12,10,15,9,10,0,3,0,23,21,13,20,17,16,15,23,3,12,13,26,16,9,23,3,18,15,11,5,18,17,5,25,3,0,18,21,2,9,12,0,20]

def threeA : List ℤ := [27,24,2,16,11,14,19,0,23,11,23,20,7,19,1,11,7,9,9,19,19,16,26,1,14,15,15,4,11,21,9,27,17,2,3,13,13,3,18,27,1,1,11,20,15,3,24,14,0,13,7,7,25,5,25,26,26,24,27,27,12,15,15,10,25,14,4,11,12,1,15,7,13,19,21,27,14,25,19,26,28]

def threeC : List ℤ := [5,4,12,22,6,19,5,12,20,3,15,27,8,18,24,9,25,25,1,19,22,19,20,21,6,28,3,25,27,5,15,12,16,11,26,15,22,15,7,12,13,4,5,14,26,8,7,13,23,11,28,26,15,8,22,15,0,20,28,12,5,26,2,21,22,6,1,26,25,8,12,23,22,9,4,12,16,0,1,21,7]

theorem read_monic (h : Zeroes σ ps) (hp : Nat.Prime m)
    (hc : modProof 29 ps (0,0,Horner.monic m 1 l) r = true) :
    Packed.monicVal (σ m) l = 0 := by
  have he : Check.eval σ (Horner.monic m 1 l) = 0 := h.modProof hc
  simpa only [Horner.monic_eval,value_prime _ hp,Nat.cast_one,one_mul] using he

theorem read_value (h : Zeroes σ ps) (hp : Nat.Prime m) (hq : Nat.Prime n)
    (hc : modProof 29 ps (0,0,add [(n,1)] (times (1,-1) (Horner.encode m l))) r = true) :
    σ n = Horner.val (σ m) l := by
  have he : Check.eval σ (add [(n,1)] (times (1,-1) (Horner.encode m l))) = 0 := h.modProof hc
  rw [Check.eval_add,eval_times,Horner.encode_eval,value_prime _ hp,Check.eval,value_prime _ hq,
    Check.eval,value_one] at he
  norm_num at he
  linear_combination he

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem single (h : Positions 1 5 L) :
    Packed.monicVal (L.coeff 0) oneP = 0 := by
  obtain ⟨σ,hs,he⟩ := Single.data h
  rw [← hs]
  exact read_monic he (by decide) (r := [(0,1,22)]) (by decide +kernel)

theorem three (h : Positions 3 8 L) :
    Packed.monicVal (L.coeff 1) threeP = 0 ∧
    L.coeff 2 = Horner.val (L.coeff 1) threeA ∧
    L.coeff 0 = Horner.val (L.coeff 1) threeC := by
  obtain ⟨σ,ha,hb,hc,he⟩ := Three.data h
  have hs := rows116 (rows39 (rows11 he))
  rw [← ha,← hb,← hc]
  exact ⟨read_monic hs (by decide) (r := [(2,1,1)]) (by decide +kernel),
    read_value hs (by decide) (by decide) (r := [(1,1,1)]) (by decide +kernel),
    read_value hs (by decide) (by decide) (r := [(0,1,1)]) (by decide +kernel)⟩

end J2.Fourteen392.Place
