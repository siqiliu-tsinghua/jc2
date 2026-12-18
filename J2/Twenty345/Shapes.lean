module

public import J2.Twenty345.Six
public import J2.Twenty345.Twins.Low
public import J2.Twenty345.Five.Eight
public import J2.Twenty345.Minor

/-! # Only five triple roots and five simple roots remain -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial Poles TwoFiftyFive.Triple

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {s : Finset K} {m : K → ℕ}
    {P Q R : Plane K} {f A : K[X]} {u c J : K}

theorem Column.two_doubles (h : Column f s m u c A) (hs : Shape s m 4 2 4 6) :
    False := by
  obtain ⟨V,hV⟩ := Good.over_prime K (by decide : Nat.Prime 5)
  obtain ⟨x,v,B,hx,hl,he⟩ := h.patch V
  have hd := h.degree
  rw [hs.triples] at hd
  obtain ⟨_,_,_,_,_,h'⟩ := hx.four hl (by omega) h.count h.total hs.triples
    (by rw [hs.doubles]; decide) hs.singles.le
  exact Twins.impossible h'

theorem Column.five (h : Column f s m u c A) (ht : num s m 3 = 5) :
    num s m 2 = 0 := by
  obtain ⟨V,hV⟩ := Good.over_prime K (by decide : Nat.Prime 5)
  obtain ⟨x,v,B,hx,hl,he⟩ := h.patch V
  have hd := h.degree
  have hb : B.natDegree ≤ 1 := by omega
  rcases Five.after_short hx hl hb ⟨ht,h.total⟩ h.count with hp|⟨y,w,E,z,q,p,l,g,he',hw⟩
  · exact hp.1
  exact (g.long p l (he'.le.trans hb) hw h.count).false.elim

abbrev Remaining (s : Finset K) (m : K → ℕ) := Shape s m 5 0 5 6

theorem Column.remaining_of_four (a : Column f s m u c A)
    (h : (group f 3).card = 4 → 2 ≤ (group f 2).card) :
    Remaining s m := by
  have h₄ (ht : num s m 3 = 4) : 2 ≤ num s m 2 := by
    rw [num,a.roots] at ht
    rw [num,a.doubles]
    exact h ht
  rcases a.shapes with v|v|v
  · have := h₄ v.triples
    rw [v.doubles] at this
    contradiction
  · have := h₄ v.triples
    rw [v.doubles] at this
    contradiction
  rcases v with v|v|v|v|v|v
  · exact (a.two_doubles v).elim
  · exact (a.three_doubles v).elim
  · exact v
  · have := a.five v.triples
    rw [v.doubles] at this
    contradiction
  · have := a.five v.triples
    rw [v.doubles] at this
    contradiction
  exact (a.six v).elim

theorem Input.remaining (h : Input P Q R f J) (a : Column f s m u c A) :
    Remaining s m :=
  a.remaining_of_four h.four

theorem Input.profile (h : Input P Q R f J) :
    (group f 3).card = 5 ∧ (group f 2).card = 0 := by
  obtain ⟨_,_,_,_,_,a⟩ := h.column
  have hs := h.remaining a
  rw [← a.roots,← a.doubles]
  exact ⟨hs.triples,hs.doubles⟩

end J2.Twenty345
