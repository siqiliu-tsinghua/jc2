module

public import J2.ThreeEightyFour.QuinticMatrix

/-! # Reading the four polynomial variations as a single vector -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Polynomial Residue Poles Cluster CommonRow Check.Box

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f G : K[X]} {i : ℕ}

omit [IsAlgClosed K] [CharZero K]
variable {t u p q r s : K[X]} {n : ℕ} {a d : K}

namespace Linear
open Fit

def vec (p q r s : K[X]) (i : ℕ) :=
  if i < 16 then p.coeff i
  else if i < 35 then q.coeff (i-16)
  else if i < 39 then r.coeff (i-35)
  else s.coeff (i-39)

structure Segment (v : ℕ → K) (o d : ℕ) (p : K[X]) : Prop where
  room : o+d ≤ 46
  get : ∀ i < d, v (o+i) = p.coeff i
  out : ∀ i ≥ d, p.coeff i = 0

theorem segments (h : Layer n f G t u p q r s) :
    Segment (vec p q r s) 0 16 p ∧ Segment (vec p q r s) 16 19 q ∧
    Segment (vec p q r s) 35 4 r ∧ Segment (vec p q r s) 39 7 s := by
  refine ⟨⟨by decide,?_,?_⟩,⟨by decide,?_,?_⟩,⟨by decide,?_,?_⟩,⟨by decide,?_,?_⟩⟩
  · intro i hi
    simp [vec,hi]
  · intro i hi
    by_contra he
    have := (h.sp _ he).2.2
    omega
  · intro i hi
    simp [vec,show 16+i < 35 by omega]
  · intro i hi
    by_contra he
    have := (h.sq _ he).2.2
    omega
  · intro i hi
    simp [vec,show ¬ 35+i < 16 by omega,show 35+i < 39 by omega]
  · intro i hi
    exact coeff_eq_zero_of_natDegree_lt (h.dr.trans_lt hi)
  · intro i hi
    simp [vec,show ¬ 39+i < 16 by omega,show ¬ 39+i < 35 by omega]
  · intro i hi
    exact coeff_eq_zero_of_natDegree_lt (h.ds.trans_lt hi)

theorem Segment.vanish {v : ℕ → K} {o d : ℕ} (h : Segment v o d p)
    (hz : ∀ i < 46, v i = 0) : p = 0 := by
  ext i
  rw [coeff_zero]
  by_cases hi : i < d
  · rw [← h.get i hi,hz _ (by have := h.room; omega)]
  · exact h.out i (by omega)

theorem nontrivial (h : Layer n f G t u p q r s)
    (hz : ∀ i < 46, vec p q r s i = 0) : False := by
  obtain ⟨hp,hq,hr,hs⟩ := segments h
  simpa [hp.vanish hz,hq.vanish hz,hr.vanish hz,hs.vanish hz] using h.live

theorem blocked (h : Layer n f G t u p q r s) (hi : allowed n i = false) :
    i < 46 ∧ vec p q r s i = 0 := by
  unfold allowed at hi
  split at hi
  next hl =>
    refine ⟨by omega,?_⟩
    rw [vec,ite_eq_left hl]
    by_contra he
    have hp := h.sp _ he
    simp only [decide_eq_false_iff_not] at hi
    exact hi ⟨hp.1,hp.2.1,fun hn hi => he (hi.symm ▸ h.cleanP hn)⟩
  next hl =>
    split at hi
    next hm =>
      refine ⟨by omega,?_⟩
      rw [vec,ite_eq_right hl,ite_eq_left hm]
      by_contra he
      have hq := h.sq _ he
      simp only [decide_eq_false_iff_not] at hi
      apply hi
      refine ⟨hq.1,hq.2.1,fun hn h₁ => he ?_⟩
      rw [h₁]
      exact h.cleanQ hn
    next => contradiction

end Linear

end J2.ThreeEightyFour.Quintic
