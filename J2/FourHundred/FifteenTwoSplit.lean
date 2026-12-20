module

public import J2.FourHundred.FifteenTwoEight
public import J2.FourHundred.QuarticOrbitHalves
import J2.Cover.Orbit

/-! # The eight integral diagrams and the fourth-order cover -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenTwo
open QuarticOrbit
open Polynomial Residue Poles Cluster
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w : K}
  {i j l k m n p q d N : ℕ}

abbrev left (U : Plane K) := focus 1 1 (2*15) U
abbrev right (V : Plane K) := focus 1 1 (5*15) V

structure Integral (P Q U V : Plane K) (f : K[X]) (z : K) : Prop where
  path : Shifts 2 5 3 15 P Q U V
  tie : Tie U V 2 5 15 1 1
  sheet : QuarticOrbit.Layer (left U) (right V) f 15 5 2
  heavy : f.rootMultiplicity z = 8
  other : ∀ t, t ≠ z → f.rootMultiplicity t ≤ 2

structure Fourth (P Q U V : Plane K) (f L : K[X]) : Prop where
  path : Shifts 2 5 3 15 P Q U V
  tie : Tie U V 2 5 15 5 4
  sheet : QuarticOrbit.Layer (focus 5 4 (2*15) U) (focus 5 4 (5*15) V) f 15 5 7
  orbit : Orbits f L 4 3
  masses : Opposite.masses L = [3]
  form : ∃ α β J : K, α ≠ 0 ∧ β ≠ 0 ∧ J ≠ 0 ∧
    border (focus 5 4 (2*15) U) = C α*f^2 ∧ border (focus 5 4 (5*15) V) = C β*f^5 ∧
    localJac 10 25 (focus 5 4 (2*15) U) (focus 5 4 (5*15) V) = MvPolynomial.C J * x K^28

theorem resolve (h : Chart P Q 2 5 20 3 15) :
    (∃ U V f z, Integral P Q U V f z) ∨ (∃ U V f L, Fourth P Q U V f L) := by
  obtain ⟨U,V,a,b,d,e,path,g,t,c,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g g.parent_index
    (grid_one _) (grid_one _) t c hlt s hm
  have hcases : (live 2 5 20 3 15 0 1 15).all (fun w =>
      decide (w.a = 1 ∧ w.b = 1 ∧ w.d = 5 ∧ w.e = 2 ∧
        (w.zero = 8 ∨ 8 ∈ w.orders) ∧ (w.zero ≤ 2 ∨ w.zero = 8) ∧
        (∀ x ∈ w.orders, x ≤ 2 ∨ x = 8) ∨ w.a = 5 ∧ w.b = 4 ∧ w.d = 5 ∧ w.e = 7 ∧
        w.zero = 3 ∧ w.orders = [3])) = true := by decide +kernel
  have hn := s.col_ne t.bp
  rcases of_decide_eq_true (List.all_eq_true.mp hcases _ hL) with
    ⟨rfl,rfl,rfl,rfl,h₀,h₁,h₂⟩|⟨rfl,rfl,rfl,rfl,h₀,hl⟩
  · obtain ⟨z,hz⟩ : ∃ z : K, (col H).rootMultiplicity z = 8 := by
      rcases h₀ with h₀|h₀
      · exact ⟨0,h₀⟩
      obtain ⟨z,_,hz⟩ := Cluster.realize hn ho h₀
      exact ⟨z,hz⟩
    have hy := layer g t c s
    have hz' := (GD.unit_order hn _).trans hz
    refine .inl ⟨_,_,_,_,path,t,hy,hz',?_⟩
    change (col H).rootMultiplicity 0 ≤ 2 ∨ (col H).rootMultiplicity 0 = 8 at h₁
    intro u hu
    have hr := Cover.two_orders hy.monic.ne_zero hu
    rw [hz',hy.degree] at hr
    by_cases he : u = 0
    · rw [he,GD.unit_order hn] at hr ⊢
      omega
    by_contra! hw
    rw [ho.order he] at hw hr
    have hh := h₂ (L.rootMultiplicity (u^1)) ((Opposite.masses_mem L).mpr
      ⟨_,(GD.root_mem ho.ne).mpr (show 0 < _ by omega),rfl⟩)
    omega
  · rw [show (col H).rootMultiplicity 0 = 3 from h₀] at ho
    obtain ⟨_,_,⟨α,ha,hp⟩,⟨β,hb,hq⟩⟩ := s.normalized t
    obtain ⟨J,hJ,hj⟩ := Cluster.source g t c
    exact .inr ⟨_,_,_,_,path,t,layer g t c s,ho,hl,α,β,J,ha,hb,hJ,hp,hq,hj⟩

end J2.FourHundred.FifteenTwo
