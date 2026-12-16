module

public import J2.Eightfold.Screen
public import J2.Path.UniqueCenter

/-! # Translating a second heavy point into the screened horizontal table -/

@[expose] public section
noncomputable section
namespace J2
open Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q T : Plane K} {t : K}
    {r s A b lo hi N : ℕ}

/-- Any other heavy point has its own route through all proved screens.
    In particular this uses the same table as the final degree check. -/
theorem Horizontal.screened (h : Horizontal P Q T r s A b)
    (ht : b < (row T).rootMultiplicity t) (hl : lo ≤ s*(A+b)) (hh : s*(A+b) ≤ hi) :
    ∃ (H : Plane K) (z : K) (M B u v D c k : ℕ) (path : Route),
      Routed (translateX t P) (translateX t Q) H z r s A b M B u v D c k path ∧
      path.endpoint = (row T).rootMultiplicity t ∧
      (Edge.mk M B u v D c k,path) ∈ sites (afterNine lo hi) r s A b := by
  obtain ⟨H,z,M,B,u,v,D,c,k,path,g,he,hm⟩ := h.routed ht hl hh
  have hc : track r s A b M B u v D c k path (Opposite.masses (row T)) ∈ afterNine lo hi := by
    refine List.mem_filter.mpr ⟨g.remaining_mem hm,?_⟩
    simp only [Track.nine,track,Nat.add_sub_cancel,Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr (nine_excludes g.centered.toNormal)
  exact ⟨H,z,M,B,u,v,D,c,k,path,g,he,List.mem_map.mpr
    ⟨_,List.mem_filter.mpr ⟨hc,decide_eq_true ⟨rfl,rfl,rfl,rfl⟩⟩,rfl⟩⟩

theorem Horizontal.no_second (h : Horizontal P Q T r s A b)
    (hc : Centered P Q r s A b N) (hl : lo ≤ s*(A+b)) (hh : s*(A+b) ≤ hi)
    (hs : (sites (afterNine lo hi) r s A b).all (fun p => decide (A < N+p.2.endpoint)) = true) :
    ∀ t : K, t ≠ 0 → (row T).rootMultiplicity t ≤ b := by
  intro t ht
  by_contra! he
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hi,hm⟩ := h.screened he hl hh
  have h₀ := of_decide_eq_true (List.all_eq_true.mp hs _ hm)
  dsimp only at h₀
  have hx := Cover.two_orders h.ne ht
  rw [h.order_zero hc,h.degree] at hx
  omega

end J2
