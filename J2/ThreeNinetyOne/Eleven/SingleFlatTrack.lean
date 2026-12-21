module

public import J2.ThreeNinetyOne.Eleven.SingleScale
public import J2.ThreeNinetyOne.Eleven.SingleFlat

/-! # Matching the zero-velocity errors with the comparison tables -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Single

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Check.Packed
namespace Flat

variable {plain : Bool} {x : ℕ → ResidueField O} {σ : ℕ → K}

def point (plain : Bool) (h : K[X]) (u : K) (i : ℕ) :=
  if i = 2 then h.coeff 2
  else if i = 3 then h.coeff 7-(sample plain 7:K)
  else if i = 5 then u else 0

def errors (plain : Bool) (h : K[X]) (z : K) (σ : ℕ → K) (i : ℕ) :=
  if i = 0 then 7
  else if i = 1 then Check.value σ 125
  else if i = 2 then Check.value σ (if plain then 20 else 4)
  else if i = 3 then (if plain then Check.value σ 12 else 0)
  else if i = 4 then (if plain then Check.value σ 16 else 0)
  else if i < 52 then h.coeff (i-3)-Check.eval σ (seed plain (i-3)).ref
  else z

theorem small (y : Normal O plain h u 1 z) (hu : Red O u 0) (i : ℕ) :
    Red O (point plain h u i) 0 := by
  unfold point
  split
  · simpa only [(start _ plain).h₂] using y.reduction 2 (by decide)
  split
  · have hr : Red O (h.coeff 7) (sample plain 7) := y.reduction 7 (by decide)
    simpa only [sub_self] using hr.sub (Red.int O (sample plain 7))
  split
  · exact hu
  exact Red.zero O

theorem origin_seed (plain : Bool) :
    ∀ i : Fin 49, origin (seed plain i).ref = (seed plain i).c := by
  cases plain <;> decide +kernel

theorem fixes (h : K[X]) (u z : K) (plain : Bool)
    (hi : 65 ≤ i) (hi' : i < if plain then 67 else 69) :
    fixedIndex i < 53 ∧
      errors plain h z (point plain h u) (fixedIndex i) = 0 := by
  have he : (seed plain 2).ref = [(2,1)] := by cases plain <;> rfl
  have hf : (seed plain 7).ref = [(1,sample plain 7),(3,1)] := by cases plain <;> rfl
  have h₂ : Nat.Prime 2 := by decide
  have h₃ : Nat.Prime 3 := by decide
  cases plain <;> simp only [Bool.false_eq_true,↓reduceIte] at hi' <;>
    interval_cases i <;>
    norm_num [errors,fixedIndex,he,hf,Check.eval,Check.value_prime _ h₂,Check.value_prime _ h₃,
      Check.value_one,point]

theorem frame (y : Normal O plain h u 1 z) (hu : Red O u 0)
    (hr : ∀ i < 53, Red O (d*errors plain h z (point plain h u) i) (x i)) :
    Scale O (point plain h u) d 53 x (generators plain) := by
  refine ⟨by decide,small y hu,hr 0 (by decide),?_⟩
  intro g hg
  cases plain <;> simp only [generators,Bool.false_eq_true,↓reduceIte,
    List.mem_cons,List.not_mem_nil,or_false] at hg
  · rcases hg with rfl|rfl
    · exact ⟨by decide,hr 1 (by decide)⟩
    exact ⟨by decide,hr 2 (by decide)⟩
  rcases hg with rfl|rfl|rfl|rfl
  · exact ⟨by decide,hr 1 (by decide)⟩
  · exact ⟨by decide,hr 2 (by decide)⟩
  · exact ⟨by decide,hr 3 (by decide)⟩
  exact ⟨by decide,hr 4 (by decide)⟩

theorem inputs (y : Normal O plain h u 1 z)
    (fr : Scale O σ d 53 x (generators plain))
    (hr : ∀ i < 53, Red O (d*errors plain h z σ i) (x i)) :
    Match (Follows fr) 49 (seed plain) h.coeff := by
  intro i hi
  by_cases hl : 2 ≤ i
  · apply fr.track (y.reduction i hi) (origin_seed plain ⟨i,hi⟩) (by omega : 3+i < 53)
    · simp only [seed,ite_eq_right (not_lt.mpr hl)]
    simpa only [errors,show 3+i ≠ 0 by omega,show 3+i ≠ 1 by omega,show 3+i ≠ 2 by omega,
      show 3+i ≠ 3 by omega,show 3+i ≠ 4 by omega,show 3+i < 52 by omega,↓reduceIte,
      Nat.add_sub_cancel_left] using hr (3+i) (by omega)
  interval_cases i
  · rw [y.unit,show seed plain 0 = ((1:ℕ):Expansion) by cases plain <;> rfl]
    simpa only [Nat.cast_one] using fr.num 1
  rw [y.first,show seed plain 1 = ((1:ℕ):Expansion) by cases plain <;> rfl]
  simpa only [Nat.cast_one] using fr.num 1

theorem all [CharP (ResidueField O) 7] (y : Normal O plain h u 1 z) (hz : Red O z 0)
    (fr : Scale O (point plain h u) d 53 x (generators plain))
    (hr : ∀ i < 53, Red O (d*errors plain h z (point plain h u) i) (x i)) :
    ∀ i < (if plain then 67 else 69), Follows fr (table plain i) 0 := by
  intro i hi
  by_cases he : i < 65
  · have hv : Follows fr vel u := by
      apply fr.exact rfl rfl
      norm_num [vel,Check.eval,Check.value_prime _ (by decide : Nat.Prime 5),point]
    have hg : Follows fr gap z := by
      apply fr.track (by simpa [gap] using hz) rfl (by decide : 52 < 53) rfl
      simpa [gap,Check.eval,errors] using hr 52 (by decide)
    have ha := compact_ok (inputs y fr hr) hv (fr.num 1) hg i he
    simpa only [table,he,↓reduceIte,Nat.cast_one,y.rows i he] using ha
  obtain ⟨hl,hv⟩ := fixes h u z plain (by omega : 65 ≤ i) hi
  have ht := (hr _ hl).of_eq_zero (by rw [hv,mul_zero])
  simpa only [table,he,↓reduceIte] using fr.axis hl ht

end Flat

end Single

end J2.ThreeNinetyOne.Eleven
