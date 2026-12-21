module

public import J2.ThreeNinetyOne.Eleven.ThirteenChordProof
public import J2.ThreeNinetyOne.Eleven.ThirteenChordFrame
public import J2.ThreeNinetyOne.Eleven.ThirteenSyncBase

/-! # Both multipliers have poles in the diagonal case -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic Tangent Single Check.Packed Check.LinearMod
namespace Chord

variable {w t : K} {x : ℕ → ResidueField O} {six : Bool}

theorem lower_ok (six : Bool) (hi : i < 19) :
    Septic.Cut.Valid 59 generators kept (low six i) (obs six i) := by
  cases six
  · exact LowThree.entries ⟨i,hi⟩
  exact LowSix.entries ⟨i,hi⟩

theorem column (six : Bool) (hi : i < 59) :
    Septic.Cut.Valid 59 generators kept (table six (selected i)) (original six i) := by
  cases six
  · exact MainThree.entries ⟨i,hi⟩
  exact MainSix.entries ⟨i,hi⟩

theorem verified (six : Bool) : ∀ i j : Fin 59,
    (product 59 (packed (inverse six)) (packed (original six)) i j-identity i j) % 7 = 0 := by
  cases six
  · exact fun i => InverseThree.entries i
  exact fun i => InverseSix.entries i

variable [CharP (ResidueField O) 7] [CharZero K]

theorem read (y : Sync.Base O h w z c e q t) (hc : c ∉ O)
    (he : Red O e (if six then 6 else 3))
    (fr : Scale O (point w q) d 59 x generators)
    (hr : ∀ i < 59, Red O (d*errors six h (point w q) z
      (c⁻¹*w^2) ((e⁻¹-theta six q)*w^2) i) (x i)) (hi : i < 59) :
    action 59 (packed (original six)) x i = 0 := by
  have hh := inputs y.root y.sys.one fr hr
  have T := Wide.rules (L:=layout) fr
  have hz := gap fr y.rz (by decide : 4 < 59) (hr 4 (by decide))
  have hv := velocity fr
  have hw := window fr
  have step (j : ℕ) (hj : j < 75) :
      ∃ r : K, Wide.Tracks fr (table six j) r ∧ Red O (d*r) 0 := by
    unfold table
    dsimp only
    split
    · have h₄ := T.fourth hh (23+j) (by omega)
      rw [pow4_eq,y.sys.fourth _ (by omega) (by omega)] at h₄
      exact ⟨0,h₄,by rw [mul_zero]; exact Red.zero O⟩
    split
    · have h₅ := T.times (T.fourth hh) hh (28+(j-32)) (by omega)
      rw [pow4_eq,conv_eq,← pow_succ,y.sys.fifth _ (by omega) (by omega)] at h₅
      exact ⟨0,h₅,by rw [mul_zero]; exact Red.zero O⟩
    split
    · have h₀ := T.mean (r:=seed six) (s:=h.coeff) (fun i hi => hh i (by omega))
        (T.num 1) (T.add (T.num 1) hv) hz
      norm_num only [Nat.cast_one] at h₀
      rw [y.sys.mean] at h₀
      exact ⟨0,h₀,by rw [mul_zero]; exact Red.zero O⟩
    split
    · obtain ⟨hl,hu⟩ := fixes y (c⁻¹*w^2) ((e⁻¹-theta six q)*w^2) six (by omega : 54 ≤ j)
        (by omega)
      exact ⟨0,Wide.axis fr hl ((hr _ hl).of_eq_zero (by rw [hu,mul_zero])),
        by rw [mul_zero]; exact Red.zero O⟩
    have hc' : c ≠ 0 := fun h => hc (h.symm ▸ O.zero_mem)
    have he' : e ≠ 0 := he.ne (by
      cases six
      · exact char_ne 3 (by decide)
      exact char_ne 6 (by decide))
    have ha : Red O (c⁻¹*w^2) 0 := by simpa using (Red.reciprocal hc).mul (y.rw₀.pow 2)
    have hb : Red O ((e⁻¹-theta six q)*w^2) 0 := by
      simpa [offset] using (close y.rq hc he 10).mul (y.rw₀.pow 2)
    have vu := gap fr ha (by decide : 2 < 59) (hr 2 (by decide))
    have vv := gap fr hb (by decide : 3 < 59) (hr 3 (by decide))
    have hlt : j-56 < 19 := by omega
    obtain ⟨hl,hu⟩ := compatible T six hh hv hz (seventh fr) vu vv
    refine ⟨_,hu _ hlt,?_⟩
    have hlow := Septic.Cut.assess (hl _ hlt) hw (lower_ok six hlt)
    rw [factor y hc' he' hlt,mul_left_comm]
    simpa only [zero_mul] using (close y.rq hc he (j-56)).mul hlow
  obtain ⟨_,h₀,h₁⟩ := step (selected i) (indices ⟨i,hi⟩)
  exact (Septic.Cut.assess h₀ hw (column six hi)).eq h₁ rfl

theorem impossible [IsAlgClosed K] (y : Sync.Base O h w z c e q t)
    (he : Red O e (if six then 6 else 3)) : False := by
  obtain ⟨d,x,hr,j,hj,hn⟩ := Single.nontrivial (errors six h (point w q) z
    (c⁻¹*w^2) ((e⁻¹-theta six q)*w^2)) (by decide : 0 < 59) rfl O
  have fr := frame y.rw₀ y.rq hr
  have hz (i : ℕ) (hi : i < 59) := read y (Sync.pole y) he fr hr hi
  apply hn
  exact Check.LinearMod.injective (p:=7) (B:=packed (original six))
    (fun _ _ => by rw [sub_self,Int.zero_emod]) (verified six) hz j hj

end Chord

theorem Setup.both_poles [CharP (ResidueField O) 7] [CharZero K] [IsAlgClosed K]
    (y : Setup O f g h u v z c e U V Z) : c ∉ O ∧ e ∉ O := by
  refine ⟨y.pole,fun h => ?_⟩
  obtain ⟨E,hE⟩ := Red.exists_of_mem h
  rcases Sync.split y.base hE with rfl|rfl
  · exact Chord.impossible (six:=false) y.base hE
  exact Chord.impossible (six:=true) y.base hE

end Thirteen

end J2.ThreeNinetyOne.Eleven
