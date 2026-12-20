module

public import J2.Small360.Doubles
public import J2.Small360.Unequal
public import J2.Cluster.Normalized
public import J2.Poles.NestedSplit

/-! # The three configurations and their genuine fivefold splits -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial Poles Residue
open scoped Classical

open Cluster Opposite
variable {K : Type*} [Field K] {P Q R U V H W T : Plane K} {z J t u w : K} {f L g : K[X]}
    {D c B v a b k m n i j : ℕ}

def Setup (D c B a v : ℕ) : Prop :=
  D = 45 ∧ c = 15 ∧ B = 15 ∧ a = 7 ∧ v = 2 ∨
  D = 20 ∧ c = 13 ∧ B = 20 ∧ a = 1 ∧ v = 3 ∨
  D = 10 ∧ c = 5 ∧ B = 20 ∧ a = 1 ∧ v = 1

namespace Setup
variable (h : Setup D c B a v)
include h

theorem index : v = 1 ∨ v = 2 ∨ v = 3 := by unfold Setup at h; omega
theorem position : Position D c := by unfold Setup at h; unfold Position; omega
theorem ap : 0 < a := by unfold Setup at h; omega
theorem heavy : D < c*5 := by unfold Setup at h; omega
theorem level : 15 ≤ B ∧ B = 5*(B/5) := by unfold Setup at h; omega
theorem cut : Cut 2 3 D c 5 a 1 (5*v) (4*v) := by
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> constructor <;> decide

theorem physical {xs : List ℕ}
    (hl : (⟨a,1,5*v,4*v,i,xs⟩ : Choice) ∈ live 2 3 D c 5 0 1 5) :
    (∀ j ∈ i::xs, j ≤ 3) ∧ ∃ j ∈ i::xs, 2 ≤ j := by
  have hh : ∀ t ∈ live 2 3 D c 5 0 1 5, t.a = a → t.b = 1 →
      (∀ j ∈ t.zero::t.orders, j ≤ 3) ∧ ∃ j ∈ t.zero::t.orders, 2 ≤ j := by
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> decide +kernel
  exact hh _ hl rfl rfl

end Setup

theorem Origin.tie (h : Origin P Q D c 5 a v) : Tie P Q 2 3 5 a 1 := by
  refine ⟨h.cut.ap,h.cut.bp,h.cut.coprime,h.first,h.second,.inl ?_⟩
  have hd := h.degree
  have ho := h.order
  rw [row_order_zero] at ho
  have hn : col (front P (2*5) a 1) ≠ 0 := ne_zero_of_natDegree_gt (by rw [hd]; exact (by decide : 0 < 2*5))
  obtain ⟨m,hm,he⟩ := profile_hit (i := 1) (coeff_natTrailingDegree_ne_zero.mpr hn)
  change m 1 = (col (front P (2*5) a 1)).natTrailingDegree at he
  refine ⟨m,hm,_,h.chart.first.base,?_⟩
  intro hh
  rw [hh,idx_right] at he
  omega

/-- Split data include all translations, even when the chosen parent is zero. -/
structure ClusterAt (P Q : Plane K) (D c a v : ℕ) (z : K) (U V H : Plane K) : Prop where
  path : Shifts 2 3 c 5 (center z P) (center z Q) U V
  chart : Chart U V 2 3 D c 5
  tie : Tie U V 2 3 5 a 1
  shape : Split U V H 2 3 5 a 1
  proper : ∀ z : K, (col H).rootMultiplicity z ≠ 5
  start : z = 0 → (col H).rootMultiplicity 0 = 1

variable [CharZero K] [IsAlgClosed K]

theorem clusters (h : Setup D c B a v) (g : Origin P Q D c 5 a v)
    (k : Chart (center z P) (center z Q) 2 3 D c 5) :
    ∃ U V H, ClusterAt P Q D c a v z U V H := by
  by_cases hz : z = 0
  · subst z
    obtain ⟨H,s⟩ := g.chart.split g.tie h.cut (by have := h.index; omega)
    obtain ⟨x,hx,hs⟩ := split_power s
    have hn := s.col_ne (by decide)
    have hr : Shifts 2 3 c 5 (center (0:K) P) (center (0:K) Q) P Q := by
      simp only [center,map_zero,add_zero,subst_id]
      exact .refl
    refine ⟨P,Q,H,hr,g.chart,g.tie,s,?_,?_⟩
    · intro t
      have hm := g.mixed t
      rw [hs,order_square hx hn] at hm
      omega
    intro _
    have hm := g.order
    rw [hs,order_square hx hn] at hm
    omega
  obtain ⟨U,V,H,L,b,d,e,path,h',w,_,s,hm,_,_,hw⟩ := g.five h.position k
  have hb : b = a := by unfold Setup at h; omega
  subst b
  exact ⟨U,V,H,path,h',w,s,hm,fun he => (hz he).elim⟩

end J2.Small360
