module

public import J2.ThreeNinetyOne.Eleven.SingleQuad

/-! # Scaled errors in the two evaluations of a quadratic direction -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Single

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Check.Packed
namespace Quad

variable {plain : Bool} {x : ℕ → ResidueField O} {σ : ℕ → K}

def point (plain : Bool) (h : K[X]) (i : ℕ) :=
  if i = 2 then h.coeff 2 else if i = 3 then h.coeff 7-(sample plain 7:K) else 0

def errors (plain : Bool) (h : K[X]) (v : K) (σ : ℕ → K) (i : ℕ) :=
  if i = 0 then 7
  else if i = 1 then Check.value σ 4
  else if i < 49 then h.coeff i-Check.eval σ (seed plain i).ref
  else v-Check.eval σ vel.ref

theorem small (y : Normal O plain h 1 v z) (i : ℕ) :
    Red O (point plain h i) 0 := by
  unfold point
  split
  · simpa only [(start _ plain).h₂] using y.reduction 2 (by decide)
  split
  · have hr : Red O (h.coeff 7) (sample plain 7) := y.reduction 7 (by decide)
    simpa only [sub_self] using hr.sub (Red.int O (sample plain 7))
  exact Red.zero O

theorem origin_seed (plain : Bool) :
    ∀ i : Fin 49, origin (seed plain i).ref = (seed plain i).c := by
  cases plain <;> decide +kernel

theorem fixes (h : K[X]) (v : K) (plain : Bool) :
    errors plain h v (point plain h) 2 = 0 ∧ errors plain h v (point plain h) 7 = 0 := by
  have he : (seed plain 2).ref = [(2,1)] := by cases plain <;> rfl
  have hf : (seed plain 7).ref = [(1,sample plain 7),(3,1)] := by cases plain <;> rfl
  have h₂ : Nat.Prime 2 := by decide
  have h₃ : Nat.Prime 3 := by decide
  norm_num [errors,he,hf,Check.eval,Check.value_prime _ h₂,Check.value_prime _ h₃,
    Check.value_one,point]

theorem frame (y : Normal O plain h 1 v z)
    (hr : ∀ i < 50, Red O (d*errors plain h v (point plain h) i) (x i)) :
    Scale O (point plain h) d 50 x generators := by
  refine ⟨by decide,small y,hr 0 (by decide),?_⟩
  intro g hg
  simp only [generators,List.mem_singleton] at hg
  subst g
  exact ⟨by decide,hr 1 (by decide)⟩

theorem inputs (y : Normal O plain h 1 v z)
    (fr : Scale O σ d 50 x generators)
    (hr : ∀ i < 50, Red O (d*errors plain h v σ i) (x i)) :
    Match (Follows fr) 49 (seed plain) h.coeff := by
  intro i hi
  by_cases hl : 2 ≤ i
  · apply fr.track (y.reduction i hi) (origin_seed plain ⟨i,hi⟩) (by omega : i < 50)
    · simp only [seed,ite_eq_right (not_lt.mpr hl)]
    simpa only [errors,show i ≠ 0 by omega,show i ≠ 1 by omega,hi,↓reduceIte]
      using hr i (by omega)
  interval_cases i
  · rw [y.unit,show seed plain 0 = ((1:ℕ):Expansion) by cases plain <;> rfl]
    simpa only [Nat.cast_one] using fr.num 1
  rw [y.first,show seed plain 1 = ((1:ℕ):Expansion) by cases plain <;> rfl]
  simpa only [Nat.cast_one] using fr.num 1

theorem all [CharP (ResidueField O) 7] (y : Normal O plain h 1 v z)
    (hv : Red O v 0) (hz : Red O z Z)
    (fr : Scale O (point plain h) d 50 x generators)
    (hr : ∀ i < 50, Red O (d*errors plain h v (point plain h) i) (x i)) :
    Vanish fr plain Z := by
  have zero (i : ℕ) (hi : i < 50) (he : errors plain h v (point plain h) i = 0) :
      Follows fr ⟨0,[],Tangent.axis i⟩ 0 :=
    fr.axis hi ((hr i hi).of_eq_zero (by rw [he,mul_zero]))
  have h₀ {A B : ResidueField O} (ha : Red O (d*0) A) (hb : Red O (d*0) B) :
      A + Z*(B-A) = 0 := by
    rw [ha.of_eq_zero (mul_zero _),hb.of_eq_zero (mul_zero _)]
    ring
  intro i hi
  by_cases hl : i = 47
  · have hu := zero 2 (by decide) (fixes h v plain).1
    simp only [table,hl,↓reduceIte]
    exact ⟨_,_,hu,hu,fun _ _ => h₀⟩
  by_cases hm : i < 65
  · have hg : Follows fr vel v := by
      apply fr.track (by simpa [vel] using hv) rfl (by decide : 49 < 50) rfl
      exact hr 49 (by decide)
    have ha (k : ℕ) : Follows fr (table plain k i) (equations h.coeff 1 v k i) := by
      have ht := compact_ok (inputs y fr hr) (fr.num 1) hg (fr.num k) i hm
      simpa only [table,hl,hm,↓reduceIte,Nat.cast_one] using ht
    have ha₀ := ha 0
    have ha₁ := ha 1
    rw [Nat.cast_zero] at ha₀
    rw [Nat.cast_one] at ha₁
    exact ⟨_,_,ha₀,ha₁,fun _ _ => (row_line _ _ _ hl).red hz (y.rows _ hm)⟩
  have hu := zero 7 (by decide) (fixes h v plain).2
  simp only [table,hl,hm,↓reduceIte]
  exact ⟨_,_,hu,hu,fun _ _ => h₀⟩

end Quad

end Single

end J2.ThreeNinetyOne.Eleven
