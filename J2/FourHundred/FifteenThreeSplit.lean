module

public import J2.FourHundred.FifteenThreeLayer

/-! # The two surviving shapes at order fifteen -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

abbrev left (U : Plane K) := focus 1 1 (3*15) U
abbrev right (V : Plane K) := focus 1 1 (5*15) V

structure Integral (P Q U V : Plane K) (f : K[X]) (z : K) : Prop where
  path : Shifts 3 5 3 15 P Q U V
  tie : Tie U V 3 5 15 1 1
  sheet : Sheet (left U) (right V) f 2
  heavy : f.rootMultiplicity z = 12
  other : ∀ t, t ≠ z → f.rootMultiplicity t ≤ 1

structure Fourth (P Q U V : Plane K) (f L : K[X]) : Prop where
  path : Shifts 3 5 3 15 P Q U V
  tie : Tie U V 3 5 15 5 4
  sheet : Sheet (focus 5 4 (3*15) U) (focus 5 4 (5*15) V) f 7
  orbit : Orbits f L 4 7
  masses : Opposite.masses L = [2]

theorem resolve (h : Chart P Q 3 5 20 3 15) :
    (∃ U V f z, Integral P Q U V f z) ∨ (∃ U V f L, Fourth P Q U V f L) := by
  obtain ⟨U,V,a,b,d,e,path,g,t,c,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g g.parent_index
    (grid_one _) (grid_one _) t c hlt s hm
  have hcases : (live 3 5 20 3 15 0 1 15).all (fun w =>
      decide (w.a = 1 ∧ w.b = 1 ∧ w.d = 5 ∧ w.e = 2 ∧
        (w.zero = 12 ∨ 12 ∈ w.orders) ∧ (w.zero ≤ 2 ∨ w.zero = 12) ∧
        (∀ x ∈ w.orders, x ≤ 2 ∨ x = 12) ∨ w.a = 5 ∧ w.b = 4 ∧ w.d = 5 ∧ w.e = 7 ∧
        w.zero = 7 ∧ w.orders = [2])) = true := by decide +kernel
  have hn := s.col_ne t.bp
  rcases of_decide_eq_true (List.all_eq_true.mp hcases _ hL) with
    ⟨rfl,rfl,rfl,rfl,h₀,h₁,h₂⟩|⟨rfl,rfl,rfl,rfl,h₀,hl⟩
  · obtain ⟨z,hz⟩ : ∃ z : K, (col H).rootMultiplicity z = 12 := by
      rcases h₀ with h₀|h₀
      · exact ⟨0,h₀⟩
      obtain ⟨z,_,hz⟩ := Cluster.realize hn ho h₀
      exact ⟨z,hz⟩
    have hy := sheet g t c s
    have hz' := (GD.unit_order hn _).trans hz
    refine .inl ⟨_,_,_,_,path,t,hy,hz',?_⟩
    change (col H).rootMultiplicity 0 ≤ 2 ∨ (col H).rootMultiplicity 0 = 12 at h₁
    intro u hu
    have hn2 := hy.not_two u
    have hr := Cover.two_orders hy.monic.ne_zero hu
    rw [hz',hy.degree] at hr
    by_cases he : u = 0
    · rw [he,GD.unit_order hn] at hr hn2 ⊢
      omega
    by_contra! hw
    rw [ho.order he] at hw hr hn2
    have hh := h₂ (L.rootMultiplicity (u^1)) ((Opposite.masses_mem L).mpr
      ⟨_,(GD.root_mem ho.ne).mpr (show 0 < _ by omega),rfl⟩)
    omega
  · rw [show (col H).rootMultiplicity 0 = 7 from h₀] at ho
    exact .inr ⟨_,_,_,_,path,t,sheet g t c s,ho,hl⟩

end J2.FourHundred.FifteenThree
