module

public import J2.TwinFour.Odd

/-! # Exclusion of the two conjugate quadruple pairs on the degree-324 route -/

@[expose] public section
noncomputable section
namespace J2.TwinFour
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] {P Q H T U V W R A B L M N : Plane K}
    {z w α β a b s t u v c d e l p q r J : K} {f g h F G D : K[X]} {i j k m n : ℕ}

variable [CharZero K] [IsAlgClosed K]

theorem Mothers.impossible (h : Mothers P Q f J w) : False := by
  obtain ⟨_,_,_,_,_,_,hm⟩ := h.matched
  obtain ⟨q,hl,hr⟩ := Atlas.sectors hm
  obtain ⟨U,V,hp⟩ := q.rep (Atlas.back 36 P)
  obtain ⟨A,B,hq⟩ := q.rep (Atlas.back 54 Q)
  obtain ⟨hu,ha⟩ := Atlas.boxes hl hr hp hq
  obtain ⟨rfl,hd⟩ := Atlas.symmetric_first hl hr hp hu
  have hj := Atlas.source h
  rw [hp,hq,show form q.Z q.H q.R U 0 = subst q.Z q.H U by simp [form]] at hj
  obtain ⟨a,b,c,k,hn,hk,he,ho⟩ := q.project h.jn hj
  rw [q.odd_shape] at ho
  exact q.terminal hu ha hd (q.odd_unit hu ha hn hk he) ho

theorem branch (r : Routed P Q H z 2 3 90 18 36 9 9 2 9 7 4
    ⟨90,18,[(⟨90,18,6,1,18⟩,[9])]⟩) : False := by
  obtain ⟨_,_,_,_,_,h⟩ := input r
  exact h.impossible

end J2.TwinFour
