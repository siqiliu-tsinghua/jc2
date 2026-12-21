module

public import J2.ThreeNinetyOne.Eleven.ThirteenSyncElim

/-! # Integral multipliers cannot occur in the equal-velocity case -/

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

theorem initial_zeros (y : Base O h w z c e q t) (s : Scaled O h w z q t t 0 d x) : x (extra m i) = 0 := by
  have h₁ : x 1 = 0 := s.t₂.eq (by simpa using s.left.mul y.rt :
    Red O (d*t*t) 0) (by ring)
  have h₂ : x 2 = 0 := s.wt.eq (by simpa using s.left.mul y.rw₀ :
    Red O (d*t*w) 0) (by ring)
  have h₃ : x 3 = 0 := s.qt.eq (by simpa using s.left.mul y.rq :
    Red O (d*t*q) 0) (by ring)
  have h₅ := s.right.of_eq_zero (mul_zero _)
  unfold extra
  split_ifs <;> assumption

variable [CharP (ResidueField O) 7]

theorem multiplier (O : ValuationSubring K) [CharP (ResidueField O) 7] :
    Red O (230134080:K) 1 := by
  have he : (230134080:ResidueField O) = 1 := by
    change ((230134080:ℕ):ResidueField O) = 1
    rw [CharP.natCast_eq_natCast_mod _ 7,show 230134080 % 7 = 1 by decide,Nat.cast_one]
  exact he ▸ Red.ofNat O 230134080

variable [CharZero K]

theorem first_row (y : Base O h w z c e q t) (s : Scaled O h w z q t t 0 d x)
    (hc : Red O c C) (he : Red O e E) (hi : i < 21) :
    regular x (3-C) (2-E) i = 0 := by
  have hh := (multiplier O).mul ((((hc.mul (s.read (21+i) (by omega))).add
    (he.mul (s.read (42+i) (by omega)))).add
    (((hc.sub (Red.ofNat O 3)).mul s.left).mul (Red.nat O (leadL i)))).add
    (((he.sub (Red.ofNat O 2)).mul s.left).mul (Red.nat O (leadR i))))
  have hf := (s.read i (by omega)).eq hh (by rw [linearized y.sys y.first t hi]; ring)
  unfold regular
  linear_combination hf

theorem refined_row (y : Base O h w z c e q t)
    (s : Scaled O h w z q t ((c-3)*t) ((e-2)*t) d x)
    (hc : Red O c 3) (he : Red O e 2) (hi : i < 21) :
    atRow x (equation 1 i 0) + 0*atRow x (equation 1 i 1) + 0*atRow x (equation 1 i 2) = 0 := by
  have hh := (multiplier O).mul ((((hc.mul (s.read (21+i) (by omega))).add
    (he.mul (s.read (42+i) (by omega)))).add (s.left.mul (Red.nat O (leadL i)))).add
    (s.right.mul (Red.nat O (leadR i))))
  have hf := (s.read i (by omega)).eq hh (by rw [linearized y.sys y.first t hi]; ring)
  simp only [equation,hi.not_ge,↓reduceIte,zero_mul,add_zero,map_sub,map_nsmul,eval_obs,
    axis_eval (by decide : 4 < 16),axis_eval (by decide : 5 < 16)]
  norm_num [nsmul_eq_mul]
  linear_combination hf

variable [IsAlgClosed K]

theorem refined (y : Base O h w z c e q t) (hc : Red O c 3) (he : Red O e 2) : False := by
  obtain ⟨d,x,s⟩ := scale y ((c-3)*t) ((e-2)*t)
  have hx := satisfies (r:=21) (mode:=1) (a:=0) (b:=0) (x:=x)
    (fun _ hi => refined_row y s hc he hi)
  have ht := square_zero hx one_ne_zero
  have hw := (s.wt.pow 2).eq (s.w₂.mul s.t₂) (by ring)
  rw [ht,mul_zero,sq,mul_self_eq_zero] at hw
  have hs : Rise.Satisfies 16 22 (system 1) (weights (0:ResidueField O) 0) x := by
    apply satisfies
    intro i hi
    by_cases hl : i < 21
    · exact refined_row y s hc he hl
    exact additional (by omega) (by simpa [extra] using hw)
  obtain ⟨j,hj,hn⟩ := s.active
  exact hn (Refined.vanish hs one_ne_zero j hj)

theorem integral (y : Base O h w z c e q t) (hc : Red O c C) (he : Red O e E) : False := by
  obtain ⟨d,x,s⟩ := scale y t 0
  have hs : Rise.Satisfies 16 25 (system 0) (weights (3-C) (2-E)) x := by
    apply satisfies
    intro i hi
    by_cases hl : i < 21
    · rw [ordinary hl (by decide) (by simp)]
      exact first_row y s hc he hl
    exact additional (by omega) (initial_zeros y s)
  obtain ⟨j,hj,hn⟩ := s.active
  by_cases h₁ : 3 = C
  · subst C
    by_cases h₂ : 2 = E
    · subst E; exact refined y hc he
    exact hn (RightDiff.vanish hs one_ne_zero (sub_ne_zero.mpr h₂) j hj)
  exact hn (LeftDiff.vanish hs one_ne_zero (sub_ne_zero.mpr h₁) j hj)

end Sync

end Thirteen

end J2.ThreeNinetyOne.Eleven
