module

public import J2.TwinFifteen.Scene
public import J2.Poles.Forced
import J2.Poles.Five

/-! # One octuple centre and seven simple centres, without a preceding shift -/

@[expose] public section
noncomputable section
namespace J2.TwinFifteen
open Polynomial Residue Poles CommonRow Cluster Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H G R S T : Plane K} {f L A B : K[X]} {z w a b c J v : K} {i j k n m l N : ℕ}

structure Fork (P Q H : Plane K) (w : K) : Prop where
  chart : Chart P Q 2 3 18 3 15
  tie : Tie P Q 2 3 15 1 1
  cut : Cut 2 3 18 3 15 1 1 3 2
  split : Split P Q H 2 3 15 1 1
  light : ∀ x, (col H).rootMultiplicity x ≤ 1 ∨ (col H).rootMultiplicity x = 8
  heavy : (col H).rootMultiplicity w = 8

theorem Scene.fork (h : Scene P Q f J z) (ha : f.rootMultiplicity a = 15) :
    ∃ H w, Fork (center a P) (center a Q) H w := by
  have hp := Cluster.index (D := 18) (l := [15]) h.monic.ne_zero
    (by decide : 0 < 2) (one_ne_zero (α := K)) a (P := center a P)
    (by rw [border_center,h.first,pow_comp,map_one,one_mul])
    (by simpa using (show ∃ x, f.rootMultiplicity x = 15 from ⟨a,ha⟩))
  change Parent _ 2 18 3 at hp
  obtain ⟨U,V,H,i,j,d,e,L,path,h',t,u,g,ho,hl⟩ :=
    h.index.choices ha (h.toFace.chart ha (by decide)) hp (by decide +kernel)
  have he : ∀ x ∈ (live 2 3 18 3 3 0 1 15).filter (compatible 2 3 18 78),
      x.a = 1 ∧ x.b = 1 ∧ x.d = 3 ∧ x.e = 2 ∧ (x.zero = 8 ∨ 8 ∈ x.orders) ∧
      (x.zero ≤ 1 ∨ x.zero = 8) ∧ ∀ n ∈ x.orders, n ≤ 1 ∨ n = 8 := by
    decide +kernel
  obtain ⟨rfl,rfl,rfl,rfl,hm,hz,hl'⟩ := he _ hl
  obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
  have ht := g.col_ne t.bp
  have hmass (x : K) : (col H).rootMultiplicity x ≤ 1 ∨ (col H).rootMultiplicity x = 8 := by
    by_cases hn : x = 0
    · subst x; exact hz
    rw [← GD.unit_order ht,ho.order hn]
    by_cases hk : L.rootMultiplicity (x^1) = 0
    · omega
    exact hl' _ ((masses_mem L).mpr ⟨_,(GD.root_mem ho.ne).mpr (by omega),rfl⟩)
  rcases hm with hm|hm
  · exact ⟨_,0,h',t,u,g,hmass,hm⟩
  obtain ⟨w,_,hw⟩ := Cluster.realize ht ho hm
  exact ⟨_,w,h',t,u,g,hmass,hw⟩

namespace Fork

variable (h : Fork P Q H w)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem small (hz : z ≠ w) : (col H).rootMultiplicity z ≤ 1 := by
  have he := Cover.two_orders (h.split.col_ne h.tie.bp) hz
  rw [h.heavy,h.split.degree h.tie.bp] at he
  exact (h.light z).resolve_right (by omega)

omit [IsAlgClosed K] in
theorem child : Chart (center w (focus 1 1 30 P)) (center w (focus 1 1 45 Q)) 2 3 3 2 8 :=
  h.chart.child h.tie h.cut h.split w h.heavy (by decide)

theorem terminal : Tie (center w (focus 1 1 30 P)) (center w (focus 1 1 45 Q)) 2 3 8 1 3 := by
  obtain ⟨U,V,path,_,t⟩ := h.child.forced (by decide +kernel) (by decide : Nat.Coprime 1 3) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial h.child (by decide)
  exact t

end Fork

end J2.TwinFifteen
