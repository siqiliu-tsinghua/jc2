module

public import J2.ThreeNinetyOne.Eleven.ThirteenSyncPole
public import J2.ThreeNinetyOne.Eleven.ThirteenSyncRoots

/-! # The two possible integral residues of the second multiplier -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic Check.LinearMod
namespace Sync

variable {x : ℕ → ResidueField O} {w t : K} {E : ResidueField O}

theorem after : ∀ i : Fin 10, leadL (10+i.val) = 0 := by decide +kernel

variable [CharP (ResidueField O) 7] [CharZero K]

theorem pole_left (y : Base O h w z c e q t) (s : Scaled O h w z q t t 0 d x)
    (hc : c ∉ O) (hi : i < 10) :
    response x (21+i)+leadL i*x 4 = 0 := by
  have hn : c ≠ 0 := fun h => hc (h.symm ▸ O.zero_mem)
  have h₀ := Red.reciprocal hc
  have h₁ : Red O (c⁻¹*c) 1 := by rw [inv_mul_cancel₀ hn]; exact Red.one _
  have hh := (multiplier O).mul ((h₁.mul (s.read (21+i) (by omega))).add
    (((h₁.sub (h₀.mul (Red.ofNat O 3))).mul s.left).mul (Red.nat O (leadL i))))
  have hr : leadR i = 0 := before ⟨i,hi⟩
  have hf := (h₀.mul (s.read i (by omega))).eq hh (by
    rw [linearized y.sys y.first t (by omega : i < 21),hr,no_right hi,Nat.cast_zero]
    ring)
  linear_combination -hf

theorem single_right (y : Base O h w z c e q t) (s : Scaled O h w z q t t 0 d x)
    (he : Red O e E) (hl : 10 ≤ i) (hi : i < 20) :
    response x i+2*(leadR i*x 4) = E*(response x (42+i)+leadR i*x 4) := by
  have hh := (multiplier O).mul ((he.mul (s.read (42+i) (by omega))).add
    (((he.sub (Red.ofNat O 2)).mul s.left).mul (Red.nat O (leadR i))))
  have hr : leadL i = 0 := by
    simpa only [Nat.add_sub_cancel' hl] using after ⟨i-10,by omega⟩
  have ht : adjusted h.coeff (1+w) z t (21+i) = 0 := by
    simp [adjusted,colL,hl,hi,hr,show 21+i < 42 by omega]
  have hf := (s.read i (by omega)).eq hh (by
    rw [linearized y.sys y.first t (by omega : i < 21),hr,ht,Nat.cast_zero]
    ring)
  linear_combination hf

namespace Roots

omit [CharZero K] in
theorem assembled {x : ℕ → K} {a : K}
    (hl : ∀ i < 10, response x (21+i)+leadL i*x 4 = 0)
    (hr : ∀ i, 10 ≤ i → i < 20 →
      response x i+2*(leadR i*x 4) = a*(response x (42+i)+leadR i*x 4))
    (hz : ∀ i, x (extra 0 i) = 0) :
    Rise.Satisfies 16 34 matrix (weights (3-a) (a-6)) x := by
  intro i hi
  change ∑ t ∈ Finset.range 3, weights (3-a) (a-6) t * atRow x (line i t) = 0
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero]
  simp only [weights,↓reduceIte,show (1:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 0 by decide,
    show (2:ℕ) ≠ 1 by decide,zero_add,one_mul]
  have h₄ := axis_eval (x:=x) (by decide : 4 < 16)
  by_cases h₃ : 30 ≤ i
  · have he : extra 0 (i-9) < 16 := by unfold extra; split_ifs <;> decide
    norm_num [line,h₃,axis_eval he,hz]
  by_cases h₁ : i < 10
  · simp only [line,h₃,h₁,↓reduceIte,show (1:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 0 by decide,
      map_add,map_zero,mul_zero,add_zero,map_nsmul,h₄,eval_obs]
    simpa [nsmul_eq_mul] using hl i h₁
  by_cases h₂ : 20 ≤ i
  · simp only [line,h₃,h₁,h₂,↓reduceIte,show (1:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 0 by decide,
      show (1:ℕ) ≠ 2 by decide,map_add,map_zero,mul_zero,add_zero,map_sub,map_neg,map_nsmul,
      h₄,eval_obs]
    norm_num [nsmul_eq_mul]
    linear_combination hr (i-10) (by omega) (by omega)
  simp only [line,h₃,h₁,h₂,↓reduceIte,show (1:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 0 by decide,
    show (2:ℕ) ≠ 1 by decide,map_add,map_zero,mul_zero,add_zero,map_sub,map_nsmul,h₄,eval_obs]
  norm_num [nsmul_eq_mul]
  linear_combination hr i (by omega) (by omega)

end Roots

theorem split [IsAlgClosed K] (y : Base O h w z c e q t) (he : Red O e E) :
    E = 3 ∨ E = 6 := by
  obtain ⟨d,x,s⟩ := scale y t 0
  have ht := Roots.assembled (fun _ hi => pole_left y s (pole y) hi)
    (fun _ => single_right y s he) (fun _ => initial_zeros y s)
  by_contra! hn
  obtain ⟨j,hj,hw⟩ := s.active
  apply hw
  refine Roots.vanish ht ?_ j hj
  intro i hi
  interval_cases i
  · exact one_ne_zero
  · exact sub_ne_zero.mpr (Ne.symm hn.1)
  exact sub_ne_zero.mpr hn.2

end Sync

end Thirteen

end J2.ThreeNinetyOne.Eleven
