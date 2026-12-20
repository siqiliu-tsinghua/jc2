module

public import J2.Sixteen400.Integer
public import J2.Twelve400.Split

/-! # The nine integral configurations and the fivefold split -/

@[expose] public section
noncomputable section
namespace J2.Sixteen400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD

variable [CharZero K] [IsAlgClosed K]

open scoped Classical

def integral (w : Choice) : Prop :=
  w.a = 1 ∧ w.b = 1 ∧ w.d = 4 ∧ w.e = 3 ∧
    (w.zero = 1 ∨ 1 ∈ w.orders) ∧ 3 ∈ w.orders ∧
    (w.zero ≤ 1 ∨ w.zero = 3) ∧ ∀ x ∈ w.orders, x = 1 ∨ x = 3

instance (w : Choice) : Decidable (integral w) := by unfold integral; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem choices : ∀ w ∈ live 3 4 20 4 16 0 1 16,
    integral w ∨ w = ⟨6,5,4,14,1,[1,1,1]⟩ := by
  decide +kernel

omit [IsAlgClosed K] in
theorem member (ho : Orbits g l 1 n) (hm : k ∈ Opposite.masses l) :
    ∃ z, g.rootMultiplicity z = k := by
  obtain ⟨z,hz,rfl⟩ := (Opposite.masses_mem l).mp hm
  have hn : z ≠ 0 := by
    intro e
    subst z
    exact ho.nz ((rootMultiplicity_pos ho.ne).mp ((root_mem ho.ne).mp hz))
  exact ⟨z,by rw [ho.order hn,pow_one]⟩

theorem integral_case (h : Data 3 4 20 4 20 6 P Q R f J)
    (hz : f.rootMultiplicity 0 = 16) (hl : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 4)
    (g : Chart P Q 3 4 20 4 16) (t : Tie P Q 3 4 16 1 1)
    (u : Cut 3 4 20 4 16 1 1 4 3) (w : Split P Q H 3 4 16 1 1)
    (ho : Orbits (unitLeading (col H)) l 1 n)
    (hs : n = 1 ∨ 1 ∈ Opposite.masses l) (ht : 3 ∈ Opposite.masses l)
    (h₀ : n ≤ 1 ∨ n = 3) (hm : ∀ x ∈ Opposite.masses l, x = 1 ∨ x = 3) : False := by
  obtain ⟨a,b,J',ha,hb,hf⟩ := normalized_child g t u w
  refine integer ⟨h,hz,hl,t.first,t.second,ha,hb,hf,?_⟩ ?_ (member ho ht)
  · intro z hn
    by_cases he : z = 0
    · subst z
      rw [ho.order_zero] at hn ⊢
      omega
    rw [ho.order he,pow_one] at hn ⊢
    by_contra! hh
    have := hm _ ((Opposite.masses_mem l).mpr ⟨z,(root_mem ho.ne).mpr (by omega),rfl⟩)
    omega
  rcases hs with rfl|hs
  · exact ⟨0,ho.order_zero⟩
  exact member ho hs

structure Scene (P Q R H : Plane K) (f l : K[X]) (J : K) : Prop where
  data : Data 3 4 20 4 20 6 P Q R f J
  main : f.rootMultiplicity 0 = 16
  light : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 4
  chart : Chart P Q 3 4 20 4 16
  tie : Tie P Q 3 4 16 6 5
  cut : Cut 3 4 20 4 16 6 5 4 14
  split : Split P Q H 3 4 16 6 5
  orbits : Orbits (unitLeading (col H)) l 5 1
  masses : Opposite.masses l = [1,1,1]

theorem reduce (h : Data 3 4 20 4 20 6 P Q R f J)
    (hz : f.rootMultiplicity 0 = 16) (hl : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 4) :
    ∃ U V S H : Plane K, ∃ l : K[X], Scene U V S H f l J := by
  have g := h.at_zero hz (by decide)
  obtain ⟨U,V,a,b,d,e,path,q,t,u,ht|⟨hlt,H,w,hm⟩⟩ := g.resolve
  · exact absurd (q.gridEnd t u ht (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split q (transfer g.parent_index path.border_eq.1)
    (grid_one _) (grid_one _) t u hlt w hm
  obtain ⟨S,hs⟩ := Fourteen400.shifted h path
  rcases choices _ hL with hL|hL
  · unfold integral at hL
    simp only at hL
    obtain ⟨rfl,rfl,rfl,rfl,h₁,h₃,h₀,hx⟩ := hL
    exact (integral_case hs hz hl q t u w ho h₁ h₃ h₀ hx).elim
  rw [Choice.mk.injEq] at hL
  obtain ⟨rfl,rfl,rfl,rfl,hz',hl'⟩ := hL
  rw [hz'] at ho
  exact ⟨_,_,_,_,_,hs,hz,hl,q,t,u,w,ho,hl'⟩

end J2.Sixteen400
