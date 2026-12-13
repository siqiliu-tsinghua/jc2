module

public import J2.TwoHundred.Central
public import J2.TwoHundred.Bound
public import J2.Residue.Isolate

/-! # Reducing the (2,6,2) profile to three pairs of simple roots -/

@[expose] public section
noncomputable section
namespace J2.TwoHundred
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V R S H : Plane K} {f g : Polynomial K} {J w t z : K}

structure Positions (f : Polynomial K) (w t : K) : Prop where
  left : w ≠ 0
  right : t ≠ 0
  sep : t ≠ w
  origin : f.rootMultiplicity 0 = 2
  heavy : f.rootMultiplicity w = 6
  light : f.rootMultiplicity t = 2

namespace Positions

variable (p : Positions f w t)
include p

omit [CharZero K] [IsAlgClosed K] in
theorem nd : [w,0,t].Nodup := by simp [p.left,p.sep.symm,p.right.symm]

omit [CharZero K] [IsAlgClosed K] in
theorem pos : ∀ z ∈ [w,0,t], 0 < f.rootMultiplicity z := by
  intro z hz
  simp at hz
  rcases hz with rfl|rfl|rfl
  · exact p.heavy.symm ▸ (by decide : 0 < 6)
  · rw [p.origin]; decide
  · rw [p.light]; decide

omit [CharZero K] [IsAlgClosed K] in
theorem total : ([w,0,t].map (fun z => f.rootMultiplicity z)).sum = 10 := by
  simp [p.origin,p.light,p.heavy]

theorem order21 (h : Input P Q R f J) (ht : Table Q (P^2) S 40 (30*2) 6)
    (he : entry S 21 39 = 0) :
    Vanishes (center w Q) ((center w P)^2) 24 200 21 := by
  have hv := (ht.forward 200).isolate_power (i := 21) h.second h.monic h.degree
    (by decide) (by decide) (by decide) p.nd p.pos p.total (h.source.swap.power 2)
    (by intro z hz; simp at hz; rcases hz with rfl|rfl
        · rw [p.origin]; decide
        · rw [p.light]; decide)
  change Value _ _ _ _ _ (entry S 21 39) at hv
  rw [p.heavy,he,map_pow] at hv
  exact hv

theorem order12 (h : Input P Q R f J) :
    Vanishes (center w P) (center w Q) 18 200 12 := by
  have he := h.vanish (i := 12) (E := 150) (F := 200) (u := 54)
    (by decide) rfl rfl (by decide) rfl (by decide)
  have hv := (h.table.forward 200).isolate_power (i := 12) h.first h.monic h.degree
    (by decide) (by decide) (by decide) p.nd p.pos p.total h.source.single
    (by intro z hz; simp at hz; rcases hz with rfl|rfl
        · rw [p.origin]; decide
        · rw [p.light]; decide)
  rw [p.heavy,he] at hv
  exact hv

theorem central (h : Input P Q R f J)
    (hn : ¬∃ (U V : Plane K) (g : Polynomial K), Stage U V g ∧ Pairs g ∧ AtIndex (child U) (upper V) 18 160 3 0) :
    ∃ U V g, Shifts 3 4 4 6 (center w P) (center w Q) U V ∧ Stage U V g ∧ Central g := by
  obtain ⟨U,V,g,path,s,hc|hp⟩ := resolve (h.chart p.heavy (by decide))
  · exact ⟨_,_,_,path,s,hc⟩
  have hv := Value.shifts (p.order12 h) (by decide) path
  exact False.elim (hn ⟨U,V,g,s,hp,hv.next (n := 4*6) (by decide) s.tie.ap s.tie.bp
    s.tie.first s.tie.second (by decide) (by decide)⟩)

end Positions

/-- Reapply the split classification after lowering the total degree.
The normalized boundary and its three marked roots are unchanged. -/
theorem to_pairs (h : Branch P Q H z 50 3 4 40 10 5 1 10 4 6) :
    ∃ (U V : Plane K) (g : Polynomial K), Stage U V g ∧ Pairs g ∧ AtIndex (child U) (upper V) 18 160 3 0 := by
  obtain ⟨P,Q,R,f,J,w,t,h,hw,ht,htw,h₀,hw₆,ht₂⟩ := profile h
  have p : Positions f w t := ⟨hw,ht,htw,h₀,hw₆,ht₂⟩
  by_contra hn
  obtain ⟨U,V,g,path,s,hc⟩ := p.central h hn
  obtain ⟨S,hS⟩ := square h
  have he : entry S 21 39 ≠ 0 :=
    fun he => s.nonzero hc (Value.power_path (p.order21 h hS he) (by decide) path)
  obtain ⟨A,B,C,h',hl⟩ := sharp h hS he
  obtain ⟨_,_,_,path',s',hc'⟩ := p.central h' hn
  exact s'.no_cube hc' path' h' hl ht hw htw h₀ ht₂ hw₆

end J2.TwoHundred
