module

public import J2.ThreeNinetyEight.Table
public import J2.ThreeNinetyEight.TwentyTwoQuiet

/-! # The fourfold branch at slope eleven over two and the remaining sixfold indices -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

open TwentyTwo CommonRow

theorem track51 (g : Routed P Q H z 2 3 110 22 110 22 11 2 22 9 4 ⟨110,22,[]⟩) : False := by
  have h := g.toBranch
  obtain ⟨w,_,hw,_⟩ := Cover.orbit h
  have hz := hw w rfl
  obtain ⟨i,hi,U,V,J,u,hp,hq,ht⟩ := reduce_choices h hz (by decide +kernel)
  rw [show candidates 2 2 3 22 9 [2,4] = [99] by decide +kernel,List.mem_singleton] at hi
  subst i
  exact no_four ⟨u,hp,hq,TwentyTwo.size h (.inl rfl) ht,.inr (.inr rfl)⟩ hz

theorem TwentyTwo.remaining (g : Routed P Q H z 2 3 110 22 110 22 11 2 22 9 6 ⟨110,22,[]⟩) :
    ∃ (U V : Plane K) (f : K[X]) (J w : K), f.rootMultiplicity w = 6 ∧
      (Scene U V f J 33 ∨ Scene U V f J 77) := by
  have h := g.toBranch
  obtain ⟨w,_,hw,_⟩ := Cover.orbit h
  have hz := hw w rfl
  obtain ⟨i,hi,U,V,J,u,hp,hq,ht⟩ := reduce_choices h hz (by decide +kernel)
  rw [show candidates 2 2 3 22 9 [2,6] = [33,77,99] by decide +kernel] at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  have s : Scene U V _ J i := ⟨u,hp,hq,TwentyTwo.size h (.inr rfl) ht,hi⟩
  refine ⟨U,V,_,J,w,hz,?_⟩
  rcases hi with rfl|rfl|rfl
  · exact .inl s
  · exact .inr s
  exact (no_six s hz).elim

end J2.ThreeNinetyEight
