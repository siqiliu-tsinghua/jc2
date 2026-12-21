module

public import J2.ThreeNinetyOne.Eleven.ThirteenSevenTableProof

/-! # Consequences of the comparison matrix for true coefficients -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Single Tangent Check.Packed Check.LinearMod

namespace Seven

variable {γ : Mode} {ξ : Point K} {x : ℕ → ResidueField O}
    {fr : Frame γ O ξ d 46 x}

def matrixRow (x : ℕ → K) := action 46 (packed matrix) x

theorem combination {r : ℕ → Narrow.Layer layout} {pl : Plan} [CharP (ResidueField O) 7]
    (hu : ∀ j ∈ pl, Tracks fr (r j.1) 0) : Tracks fr (combine r pl) 0 := by
  induction pl with
  | nil =>
    simpa only [combine,Nat.cast_zero] using num fr 0
  | cons p l ih =>
    obtain ⟨i,t⟩ := p
    have ht : Tracks fr (input t (lit 0)) (coeffs ξ t) := fixed fr rfl
    have hp := ht.mul (hu (i,t) (by simp))
    simpa only [combine,mul_zero,add_zero] using hp.add (ih (fun j hj => hu j (List.mem_cons_of_mem _ hj)))

theorem rows_zero [CharP (ResidueField O) 7]
    (w : Septic.Simultaneous h u v z a)
    (hh : Match (Tracks fr) 49 (seed reference) h.coeff)
    (hy : 47 ≤ i → i < 57 → Tracks fr (pair (i-47)) (high2 h.coeff (i-47)))
    (hz : 57 ≤ i → Tracks fr (input (third (i-57)) (lit 0)) (high3 h.coeff (i-57)))
    (hi : i < 60) :
    Tracks fr (Jet.rows (seed reference) pair (fun i => input (third i) (lit 0)) i) 0 := by
  rw [Jet.rows]
  split
  · have he := (rules fr).fourth hh (23+i) (by omega)
    rw [pow4_eq,w.fourth _ (by omega) (by omega)] at he
    exact he
  split
  · have he := (rules fr).times ((rules fr).fourth hh) hh (28+(i-26)) (by omega)
    rw [pow4_eq,conv_eq,← pow_succ,show 4+1 = 5 from rfl,w.fifth _ (by omega) (by omega)] at he
    exact he
  split
  · simpa only [sub_self] using ((rules fr).far2 hh (i-47) (by omega)).sub
      (hy (by omega) (by omega))
  simpa only [sub_self] using ((rules fr).far3 hh (i-57) (by omega)).sub (hz (by omega))

theorem apply_row [CharP (ResidueField O) 7]
    (w : Septic.Simultaneous h u v z a)
    (hi : i < 46)
    (hh : Match (Tracks fr) 49 (seed reference) h.coeff)
    (hr : Tracks fr (input rise (scaleWord (-1) (Tangent.axis 1))) 0)
    (hy : 37 ≤ i → ∀ j < 10, Tracks fr (pair j) (high2 h.coeff j))
    (hz : 37 ≤ i → ∀ j < 3, Tracks fr (input (third j) (lit 0)) (high3 h.coeff j))
    (heq : γ = 21) : matrixRow x i = 0 := by
  have he := entries ⟨i,hi⟩
  change (∀ j ∈ steps i, j.1 < limit i) ∧ Valid 21 46 (table reference (steps i)) (matrix i) at he
  rw [← heq] at he
  have ht : Tracks fr (table reference (steps i)) 0 := by
    apply combination
    intro j hj
    have hl := he.1 j hj
    unfold limit at hl
    have hj' : Tracks fr (Jet.rows (seed reference) pair (fun i => input (third i) (lit 0)) j.1) 0 := by
      split_ifs at hl <;> apply rows_zero w hh <;> intros
      all_goals first | omega | exact hy (by omega) _ (by omega) | exact hz (by omega) _ (by omega)
    simp only [actual]
    split
    · simpa only [sub_zero] using hj'.sub hr
    exact hj'
  exact (eval (M:=matrix) ht he.2).eq (Red.zero O) (mul_zero _)

theorem recover [CharP K 7] {x : ℕ → K} (hi : i < 46) :
    action 46 (packed inverse) (matrixRow x) i = x i := by
  rw [matrixRow,action_comp,Check.LinearMod.change (p:=7) invertible hi]
  simp [action,identity,hi]

theorem seven [CharP K 7] {x : ℕ → K} (hv : ∀ i < 37, matrixRow x i = 0) : x 0 = 0 := by
  rw [← recover (x:=x) (by decide : 0 < 46)]
  refine Finset.sum_eq_zero fun i hi => ?_
  by_cases h : i < 37
  · rw [hv _ h,mul_zero]
  have he : packed inverse 0 i = 0 := initial ⟨i,Finset.mem_range.mp hi⟩ (by exact not_lt.mp h)
  rw [he,Int.cast_zero,zero_mul]

theorem full [CharP K 7] {x : ℕ → K} (hv : ∀ i < 46, matrixRow x i = 0) :
    ∀ i < 46, x i = 0 := by
  intro i hi
  rw [← recover (x:=x) hi]
  exact Finset.sum_eq_zero fun j hj => by rw [hv _ (Finset.mem_range.mp hj),mul_zero]

end Seven

end Thirteen

end J2.ThreeNinetyOne.Eleven
