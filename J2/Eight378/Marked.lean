module

public import J2.ThreeSeventyNine.Table
public import J2.Eight360.Marked
public import J2.Eightfold.Link
public import J2.Path.Apply

/-! # The direct horizontal marks and the side of slope 15/4 -/

@[expose] public section
noncomputable section
namespace J2.Eight378
open Polynomial Poles Residue
open scoped Classical

open Sieve Eightfold Eight360
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H T L G R : Plane K} {z v : K} {i : ℕ}

theorem same {A b M n : ℕ} (h : Horizontal P Q T 2 3 A b) (ho : (row T).rootMultiplicity 0 = M)
    (hh : 3*(A+b) = 378) (hp : 0 < M)
    (ht : (afterNine 378 379).all (uniform A b M) = true)
    (hn : n+A < n*(A/b)) (hm : 2*n ≤ M)
    (mark : ∀ {P Q H : Plane K} {z : K}, Branch P Q H z (A+b) 2 3 M b 3 1 3 2 8 →
      Mark b (GD.unitLeading (col H)) (z^3)) : False := by
  have ha : M ∈ Opposite.masses (row T) := (Opposite.masses_mem _).mpr
    ⟨0,(GD.root_mem h.ne).mpr (ho.symm ▸ hp),ho⟩
  apply marked_places h hn
  intro t hu
  obtain ⟨L,a,N,B,u,v,D,c,k,path,hg,he,hl⟩ := h.routed hu (lo := 378) (hi := 379) hh.ge (by omega)
  have hx : track 2 3 A b N B u v D c k path (Opposite.masses (row T)) ∈ afterNine 378 379 := by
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


theorem track10 (g : Routed P Q H z 2 3 108 18 51 18 3 1 3 2 8 ⟨51,3,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  apply same h (h.order_zero g.centered) (by decide) (by decide)
    (by rw [to379]; decide +kernel) (n := 22) (by decide) (by decide)
  exact fun g => Eightfold.mark g (by decide) (by decide) (by decide +kernel)

theorem track18 (g : Routed P Q H z 2 3 105 21 60 21 3 1 3 2 8 ⟨60,3,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  apply same h (h.order_zero g.centered) (by decide) (by decide)
    (by rw [to379]; decide +kernel) (n := 27) (by decide) (by decide)
  exact fun g => Eightfold.mark g (by decide) (by decide) (by decide +kernel)

theorem track12 (g : Routed P Q H z 2 3 96 30 51 18 3 1 3 2 8
    ⟨96,6,[(⟨96,30,15,4,6⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 30 = 18+4*l := s.rise
  obtain rfl : l = 3 := by omega
  exact Eightfold.exclude_link g.toBranch s g.centered (d := 3)
    (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (Eightfold.mark g.toBranch (by decide) (by decide) (by decide +kernel))

end J2.Eight378
