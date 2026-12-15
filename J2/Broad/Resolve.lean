module

public import J2.Broad.Centre
public import J2.UnitSource.Clock

/-! # A genuine split of the outer triple after at most one translation -/

@[expose] public section
noncomputable section
namespace J2.Broad
open Polynomial Residue CommonRow Cluster

variable {K : Type*} [Field K] {P Q U V T W H : Plane K}
    {f g p q : K[X]} {z J u L v c : K} {i j k d e n a b m : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

variable [CharZero K]

structure Triple (P Q : Plane K) : Prop where
  left : Starts P (2*3)
  right : Starts Q (3*3)
  source : UnitSource 12 18 23 P Q

theorem Triple.cut (h : Triple P Q) :
    ∃ (H : Plane K), ∃ a b d e, Tie P Q 2 3 3 a b ∧ Cut 2 3 6 7 3 a b d e ∧
      e < 5*d ∧ Split P Q H 2 3 3 a b := by
  have hn : ¬Reached P Q 6 9 23 14 :=
    h.source.terminal (r := 6) (s := 9) (a := 23) (b := 14)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨a,b,t,ht⟩ := tie_before (r := 6) (s := 9) (A := 23) (B := 14)
    h.left h.right (by decide) (by decide) (by decide) (by decide) hn
  have t' : Tie P Q 2 3 3 a b := ⟨t.ap,t.bp,t.coprime,t.first,t.second,t.wide⟩
  have hb := t.bp
  have u : Cut 2 3 6 7 3 a b (b*6-a*3) (b*7-a) :=
    ⟨t.ap,t.bp,t.coprime,by omega,by omega,by omega,by omega,by omega⟩
  have hl : b*7-a < 5*(b*6-a*3) := by omega
  obtain ⟨H,hs⟩ := UnitSource.split (r := 2) (s := 3) (k := 3) (D := 6) (c := 7)
    h.source (by decide) (by decide) (by decide) (by decide) (by decide) h.left h.right t' u hl
  exact ⟨_,_,_,_,_,t',u,hl,hs⟩

/-- There is room for at most one translation, since every tie has
slope strictly below 23/14. -/
theorem Triple.resolve (h : Triple P Q) :
    ∃ (U V H : Plane K), ∃ a b d e, Shifts 2 3 7 3 P Q U V ∧
      Triple U V ∧ Tie U V 2 3 3 a b ∧ Cut 2 3 6 7 3 a b d e ∧
      e < 5*d ∧ Split U V H 2 3 3 a b ∧ ∀ z : K, (col H).rootMultiplicity z ≠ 3 := by
  obtain ⟨H,a,b,d,e,t,u,hl,hs⟩ := h.cut
  by_cases ht : ∃ z : K, (col H).rootMultiplicity z = 3
  · obtain ⟨z,hz⟩ := ht
    obtain rfl := hs.integer t.bp t.coprime (by decide) hz
    have ha : a = 1 := by
      have := u.weight
      have := u.source
      have := t.ap
      omega
    have hm : border (shiftY a z) = X := by simp [shiftY,t.ap.ne']
    have h' : Triple (subst (x K) (shiftY a z) P) (subst (x K) (shiftY a z) Q) :=
      ⟨h.left.shift hm,h.right.shift hm,h.source.shift t.ap z⟩
    obtain ⟨G,l,m,d',e',t',u',hl',hs'⟩ := h'.cut
    refine ⟨_,_,_,_,_,_,_,Shifts.refl.push t (by omega) hs hz,h',t',u',hl',hs',?_⟩
    intro w hw
    have := hs'.integer t'.bp t'.coprime (by decide) hw
    have hnext := hs.after t hz t'
    rw [ha,mul_one] at hnext
    have := u'.weight
    have := u'.source
    omega
  exact ⟨_,_,_,_,_,_,_,.refl,h,t,u,hl,hs,not_exists.mp ht⟩

end J2.Broad
