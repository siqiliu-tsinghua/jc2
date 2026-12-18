module

public import J2.ThreeSixty.Table
public import J2.ThreeNineteen.Sites
public import J2.Eightfold.Direct

/-! # The order at the origin determines all marked horizontal places -/

@[expose] public section
noncomputable section
namespace J2.Eight360
open Polynomial Poles Residue
open scoped Classical

open Sieve Eightfold

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}

def uniform (A b M : ℕ) (t : Track) : Bool :=
  decide (t.candidate.g = A+b → t.candidate.shape.r = 2 → t.candidate.shape.s = 3 →
    t.height = b → M ∈ t.horizontal →
    t.candidate.shape.edge = Edge.mk M b 3 1 3 2 8 ∧ t.route.endpoint = M)

theorem same {A b M n : ℕ} (h : Horizontal P Q T 2 3 A b) (ho : (row T).rootMultiplicity 0 = M)
    (hh : 3*(A+b) = 360) (hp : 0 < M)
    (ht : (afterNine 360 360).all (uniform A b M) = true)
    (hn : n+A < n*(A/b)) (hm : 2*n ≤ M)
    (mark : ∀ {P Q H : Plane K} {z : K}, Branch P Q H z (A+b) 2 3 M b 3 1 3 2 8 →
      Mark b (GD.unitLeading (col H)) (z^3)) : False := by
  have ha : M ∈ Opposite.masses (row T) := (Opposite.masses_mem _).mpr
    ⟨0,(GD.root_mem h.ne).mpr (ho.symm ▸ hp),ho⟩
  apply marked_places h hn
  intro t hu
  obtain ⟨L,a,N,B,u,v,D,c,k,path,hg,he,hl⟩ := h.routed hu (lo := 360) (hi := 360) hh.ge hh.le
  have hx : track 2 3 A b N B u v D c k path (Opposite.masses (row T)) ∈ afterNine 360 360 := by
    refine List.mem_filter.mpr ⟨hg.remaining_mem hl,?_⟩
    simp only [Track.nine,track,Nat.add_sub_cancel,Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr (nine_excludes hg.centered.toNormal)
  have h₀ := List.all_eq_true.mp ht _ hx
  unfold uniform at h₀
  obtain ⟨h₁,h₂⟩ := of_decide_eq_true h₀ rfl rfl rfl rfl ha
  change path.endpoint = M at h₂
  change Edge.mk N B u v D c k = Edge.mk M b 3 1 3 2 8 at h₁
  simp only [Edge.mk.injEq] at h₁
  rcases h₁ with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨by omega,_,L,a,hg.toBranch,mark hg.toBranch⟩

theorem track12 (g : Routed P Q H z 2 3 108 12 33 12 3 1 3 2 8
    ⟨33,3,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  apply same h (h.order_zero g.centered) (by decide) (by decide)
    (by rw [to360]; decide +kernel) (n := 16) (by decide) (by decide)
  exact fun g => Eightfold.mark g (by decide) (by decide) (by decide +kernel)

theorem track25 (g : Routed P Q H z 2 3 105 15 42 15 3 1 3 2 8
    ⟨42,3,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  apply same h (h.order_zero g.centered) (by decide) (by decide)
    (by rw [to360]; decide +kernel) (n := 21) (by decide) (by decide)
  exact fun g => Eightfold.mark g (by decide) (by decide) (by decide +kernel)

end J2.Eight360
