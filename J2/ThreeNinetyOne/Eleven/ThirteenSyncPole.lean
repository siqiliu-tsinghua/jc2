module

public import J2.ThreeNinetyOne.Eleven.ThirteenSyncFinite

/-! # The first multiplier must have a pole -/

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

variable {x : ℕ → ResidueField O} {w t : K} {C E : ResidueField O}

theorem before : ∀ i : Fin 10, leadR i = 0 := by decide +kernel

theorem no_right (hi : i < 10) :
    adjusted h.coeff v z t (42+i) = 0 := by
  have hr : leadR i = 0 := before ⟨i,hi⟩
  simp [adjusted,colR,hi,hr,show ¬42+i < 21 by omega]

variable [CharP (ResidueField O) 7] [CharZero K]

theorem single_row (y : Base O h w z c e q t) (s : Scaled O h w z q t t 0 d x)
    (hc : Red O c C) (hi : i < 10) :
    regular x (3-C) 0 i = 0 := by
  have hh := (multiplier O).mul ((hc.mul (s.read (21+i) (by omega))).add
    (((hc.sub (Red.ofNat O 3)).mul s.left).mul (Red.nat O (leadL i))))
  have hr : leadR i = 0 := before ⟨i,hi⟩
  have ht := (s.read (42+i) (by omega)).of_eq_zero (by rw [no_right hi,mul_zero])
  have hf := (s.read i (by omega)).eq hh (by
    rw [linearized y.sys y.first t (by omega : i < 21),hr,no_right hi,Nat.cast_zero]
    ring)
  rw [regular,ht]
  linear_combination hf

theorem pole_row (y : Base O h w z c e q t) (s : Scaled O h w z q t t 0 d x)
    (hc : Red O c C) (he : e ∉ O) (hi : i < 21) :
    response x (42+i)+leadR i*x 4 = 0 := by
  have hn : e ≠ 0 := fun h => he (h.symm ▸ O.zero_mem)
  have h₀ := Red.reciprocal he
  have h₁ : Red O (e⁻¹*e) 1 := by rw [inv_mul_cancel₀ hn]; exact Red.one _
  have hh := (multiplier O).mul (((((h₀.mul hc).mul (s.read (21+i) (by omega))).add
    (h₁.mul (s.read (42+i) (by omega)))).add
    (((h₀.mul (hc.sub (Red.ofNat O 3))).mul s.left).mul (Red.nat O (leadL i)))).add
    (((h₁.sub (h₀.mul (Red.ofNat O 2))).mul s.left).mul (Red.nat O (leadR i))))
  have hf := (h₀.mul (s.read i (by omega))).eq hh (by
    rw [linearized y.sys y.first t hi]
    ring)
  linear_combination -hf

variable [IsAlgClosed K]

theorem pole (y : Base O h w z c e q t) : c ∉ O := by
  intro h
  obtain ⟨C,hc⟩ := Red.exists_of_mem h
  by_cases he : e ∈ O
  · obtain ⟨E,hE⟩ := Red.exists_of_mem he
    exact integral y hc hE
  obtain ⟨d,x,s⟩ := scale y t 0
  have hs : Rise.Satisfies 16 25 (system 2) (weights (3-C) 0) x := by
    apply satisfies
    intro i hi
    by_cases hl : i < 21
    · by_cases hb : i < 10
      · rw [ordinary hl (by decide) (by omega)]
        exact single_row y s hc hb
      have hu (j : ℕ) : equation 2 i j =
          if j = 0 then packed values (42+i) + leadR i • identity 4 else 0 := by
        simp [equation,hl.not_ge,show 10 ≤ i by omega]
      simp only [hu,↓reduceIte,show (1:ℕ) ≠ 0 by decide,zero_mul,add_zero,map_zero,mul_zero,
        map_add,map_nsmul,eval_obs,axis_eval (by decide : 4 < 16)]
      simpa [nsmul_eq_mul] using pole_row y s hc he hl
    exact additional (by omega) (initial_zeros y s)
  obtain ⟨j,hj,hn⟩ := s.active
  exact hn (SecondPole.vanish hs one_ne_zero j hj)

end Sync

end Thirteen

end J2.ThreeNinetyOne.Eleven
