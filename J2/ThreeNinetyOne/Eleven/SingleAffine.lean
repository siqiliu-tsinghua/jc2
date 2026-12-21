module

public import J2.ThreeNinetyOne.Eleven.SingleScale

/-! # Two evaluations of the equations away from the mean -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Single

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Check.Packed

variable {σ : ℕ → K} {x : ℕ → ResidueField O} {gs : List (ℕ × ℕ)}

open Check.LinearMod

theorem Follows.read [CharP (ResidueField O) 7] {fr : Scale O σ d n x gs}
    {f : ℕ → Expansion} (h : Follows fr (f i) a) (hc : (f i).checked gs) :
    Red O (d*a) (action n (matrix gs f) x i) := by
  obtain ⟨_,_,y,hy,hr⟩ := h
  have hg : readTerms gs (f i).ref = some ((readTerms gs (f i).ref).getD (lit 0)) := by
    have hv := hc.1
    cases ht : readTerms gs (f i).ref <;> simp [ht] at hv ⊢
  obtain ⟨w,ha,ht⟩ := fr.terms hg
  have hv := (hy.add ha).read hc.2
  have he := hr.add ht
  rw [← mul_add,sub_add_cancel] at he
  rw [← hv] at he
  simpa only [action,matrix,Int.cast_natCast,Expansion.finalRow] using he

def affine (f : K → K) (z : K) := f 0 + z*(f 1-f 0)
def Line (f : K → K) := ∀ z, f z = affine f z

theorem Line.const (c : K) : Line (fun _ => c) := by simp [Line,affine]

theorem Line.mul {r : K → K} (hr : Line r) (a : K) :
    Line (fun z => a*r z) := by
  intro z
  simp only [affine]
  unfold Line affine at hr
  linear_combination a * hr z

theorem Line.sub {r s : K → K} (hr : Line r) (hs : Line s) :
    Line (fun z => r z-s z) := by
  intro z
  simp only [affine]
  unfold Line affine at hr hs
  linear_combination hr z - hs z

theorem Line.peel {r : K → ℕ → K} (hr : ∀ i, Line (fun z => r z i))
    (h : ℕ → K) (m n j i : ℕ) :
    Line (fun z => Tangent.peel h m n j (r z) i) := by
  intro z
  simp only [affine,Tangent.peel]
  unfold Line affine at hr
  linear_combination ((n+j:ℕ):K) * hr i z -
    (((n+j:ℕ):K)-((m*(i-j):ℕ):K))*back j h i * hr j z

theorem second_line (h : ℕ → K) (u v : K) (i : ℕ) :
    Line (fun z => low2 h u v z i) := by
  have hf (j : ℕ) : Line (fun z => force2 h u v z j) := by
    intro z
    simp only [affine,force2]
    ring
  exact Line.peel (Line.peel hf h 7 37 0) h 7 37 1 i

theorem third_line (h : ℕ → K) (u v : K) (i : ℕ) :
    Line (fun z => low3 h u v z i) := by
  have hf (j : ℕ) : Line (fun z => force3 h u v z j) := by
    intro z
    simp only [affine,force3]
    ring
  exact Line.peel (Line.peel (Line.peel hf h 6 31 0) h 6 31 1) h 6 31 2 i

theorem row_line (h : ℕ → K) (u v : K) (hi : i ≠ 47) :
    Line (fun z => equations h u v z i) := by
  unfold equations
  split
  · exact Line.const _
  split
  · exact Line.const _
  dsimp only
  split
  · simp_rw [mul_comm (low2 h u v _ 3)]
    exact ((second_line _ _ _ _).mul _).sub ((second_line _ _ _ _).mul _)
  simp_rw [mul_comm (low3 h u v _ 3)]
  exact ((third_line _ _ _ _).mul _).sub ((third_line _ _ _ _).mul _)

theorem Line.red {g : K → K} {A B : ResidueField O}
    (h : Line g) (hz : Red O z Z) (he : g z = 0)
    (ha : Red O (d*g 0) A) (hb : Red O (d*g 1) B) :
    A + Z*(B-A) = 0 := by
  refine (ha.add (hz.mul (hb.sub ha))).of_eq_zero ?_
  rw [h z,affine] at he
  linear_combination d * he

end Single

end J2.ThreeNinetyOne.Eleven
