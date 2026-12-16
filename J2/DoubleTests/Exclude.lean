module

public import J2.DoubleTests.Cubic
public import J2.Path.Apply
public import J2.Cover.Orbit

/-! # From orbit masses to a contradiction by full interpolation -/

@[expose] public section
noncomputable section
namespace J2.DoubleTests
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R G : Plane K} {f : Polynomial K} {J z v : K}
    {m n r s D B c γ N i j a b l E F L H : ℕ}
variable {T : Plane K} {d M u w : ℕ}

open scoped Classical

/-- The multiplicity test is done on the small orbit polynomial. The
moments and their interpolation are on all the individual roots. -/
structure Roots (f : Polynomial K) : Prop where
  zero : f.rootMultiplicity 0 = 1
  small : ∀ z : K, f.rootMultiplicity z ≤ 2
  pair : ∃ z : K, f.rootMultiplicity z = 2

theorem roots (h : Branch P Q T z d r s M B u w D c 2) (hd : D < c*2)
    (hc : ((Sieve.Edge.mk M B u w D c 2).corners r s).all
      (fun t => t.2.all (fun i => decide (i ≤ 2))) = true) :
    Roots (GD.unitLeading (col T)) := by
  obtain ⟨L,_,ho,hz⟩ := h.positions
  have hh := h.column_positions ho
  have h₀ : (GD.unitLeading (col T)).rootMultiplicity 0 = 1 := by
    obtain ⟨ha,hb⟩ := Cover.positive_zero h
    have := Nat.lt_of_mul_lt_mul_left (hb.trans_lt hd)
    omega
  obtain ⟨x,_,hx,_⟩ := Cover.orbit h
  refine ⟨h₀,?_,x,hx x rfl⟩
  intro t
  by_cases ht : t = 0
  · rw [ht,h₀]; decide
  rw [hh.order ht]
  by_contra! hn
  have hl := List.all_eq_true.mp hc _ (h.corners ho hz)
  exact hn.not_ge (of_decide_eq_true (List.all_eq_true.mp hl _
    ((Opposite.masses_mem L).mpr ⟨_,(GD.root_mem hh.ne).mpr (by omega),rfl⟩)))

theorem Roots.exclude_depth (g : Roots f) (h : Face r s D c B P Q f J) (hr : s+1 = r*2)
    (hc : c < D) (hd : D < c*2) (hB : 0 < B) (hL : B < 3*(l+1))
    (hs : Sieve.children r s D c 2 (Sieve.survives r s 2) = false)
    (hab : a.Coprime b) (hb : b = s ∨ r = 2 ∧ s = 3 ∧ b = 1)
    (he : b*((r+s)*D-c) = a*((r+s)*2-1)) (hu : b*D = a*2+d) (hp : 0 < d)
    (hi : b*i+a*(r*2-1) = a*(s*2)) (hn : a*(r*2)+(a*(s*2)+1) ≤ b*N)
    (hl : i+2*(r*D) < N)
    (hw : ((↑(r*D:ℕ):ℤ)+i-↑(s*D:ℕ))*r < ↑(r*D:ℕ))
    (hx : ∀ j < l, Test P Q (r*B) N i j) : False := by
  obtain ⟨S,hS⟩ := h.clock
  obtain ⟨t,ht⟩ := g.pair
  have hm := moments h hr g.small hc.le hd hB hs hab hb he hu hp hi hn hl hw hx
  exact hm.no_doubles h.monic hS hc (h.degree.trans_lt hL) g.zero g.small
    ⟨t,(mem_group (by decide : 0 < 2)).mpr ht⟩

theorem Roots.exclude (g : Roots f) (h : Face r s D c B P Q f J) (hr : s+1 = r*2)
    (hc : c < D) (hd : D < c*2) (hB : 0 < B) (hL : B < 3*(l+1))
    (hs : Sieve.children r s D c 2 (Sieve.survives r s 2) = false)
    (hab : a.Coprime b) (hb : b = s ∨ r = 2 ∧ s = 3 ∧ b = 1)
    (he : b*((r+s)*D-c) = a*((r+s)*2-1)) (hu : b*D = a*2+1)
    (hi : b*i+a*(r*2-1) = a*(s*2)) (hn : a*(r*2)+(a*(s*2)+1) ≤ b*N)
    (hl : i+2*(r*D) < N)
    (hw : ((↑(r*D:ℕ):ℤ)+i-↑(s*D:ℕ))*r < ↑(r*D:ℕ))
    (hx : ∀ j < l, Test P Q (r*B) N i j) : False :=
  g.exclude_depth h hr hc hd hB hL hs hab hb he hu (by decide) hi hn hl hw hx

end J2.DoubleTests
