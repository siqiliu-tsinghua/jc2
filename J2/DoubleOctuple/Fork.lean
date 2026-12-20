module

public import J2.DoubleOctuple.Scene
public import J2.Poles.Forced

/-! # The same eightfold descendant at each elevenfold centre -/

@[expose] public section
noncomputable section
namespace J2.DoubleOctuple
open Polynomial Residue Poles CommonRow Cluster Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H G R S T : Plane K} {f L A B : K[X]} {z w a b c J v : K} {i j k n m l N : ℕ}

structure Fork (P Q H : Plane K) (w : K) : Prop where
  chart : Chart P Q 2 3 44 6 11
  tie : Tie P Q 2 3 11 3 1
  cut : Cut 2 3 44 6 11 3 1 11 3
  split : Split P Q H 2 3 11 3 1
  heavy : (col H).rootMultiplicity w = 8

theorem Scene.fork (h : Scene P Q f J z) (ha : f.rootMultiplicity a = 11) :
    ∃ U V H w, Shifts 2 3 6 11 (center a P) (center a Q) U V ∧ Fork U V H w := by
  have hp := parent_of_order (D := 44) (by decide : 0 < 2) h.monic.ne_zero h.first
    (show f.rootMultiplicity a ∣ 11 by rw [ha]) a
  obtain ⟨U,V,H,i,j,d,e,L,path,h',t,u,g,ho,hl⟩ :=
    h.index.choices ha (h.toFace.chart ha (by decide)) hp (by decide +kernel)
  have he : ∀ x ∈ (live 2 3 44 6 11 0 1 11).filter (compatible 2 3 44 208),
      x.a = 3 ∧ x.b = 1 ∧ x.d = 11 ∧ x.e = 3 ∧ (x.zero = 8 ∨ 8 ∈ x.orders) := by
    decide +kernel
  obtain ⟨rfl,rfl,rfl,rfl,hm⟩ := he _ hl
  rcases hm with hm|hm
  · exact ⟨_,_,_,0,path,h',t,u,g,hm⟩
  obtain ⟨w,_,hw⟩ := Cluster.realize (g.col_ne t.bp) ho hm
  exact ⟨_,_,_,w,path,h',t,u,g,hw⟩

namespace Fork

variable (h : Fork P Q H w)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem light (hz : z ≠ w) : (col H).rootMultiplicity z ≤ 3 := by
  have he := Cover.two_orders (h.split.col_ne h.tie.bp) hz
  rw [h.heavy,h.split.degree h.tie.bp] at he
  omega

omit [IsAlgClosed K] in
theorem child : Chart (center w (focus 3 1 22 P)) (center w (focus 3 1 33 Q)) 2 3 11 3 8 :=
  h.chart.child h.tie h.cut h.split w h.heavy (by decide)

theorem terminal : ∃ U V,
    Shifts 2 3 3 8 (center w (focus 3 1 22 P)) (center w (focus 3 1 33 Q)) U V ∧
    Chart U V 2 3 11 3 8 ∧ Tie U V 2 3 8 4 3 :=
  h.child.forced (by decide +kernel) (by decide) rfl

end Fork

end J2.DoubleOctuple
