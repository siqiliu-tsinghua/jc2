module

public import J2.Path.Witness

/-! # Closing the table over every heavy root of the same horizontal row -/

@[expose] public section
noncomputable section
namespace J2
open Opposite Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q T : Plane K} {r s A b lo hi : ℕ} {t : K}

theorem Horizontal.closed (h : Horizontal P Q T r s A b)
    (hl : lo ≤ s*(A+b)) (hh : s*(A+b) ≤ hi)
    (M B u v D c k : ℕ) (path : Route) :
    (track r s A b M B u v D c k path (masses (row T))).closed (tracks lo hi) = true := by
  apply List.all_eq_true.mpr
  intro i hi'
  rw [Bool.or_eq_true]
  change i ∈ masses (row T) at hi'
  rcases le_or_gt i b with hb|hb
  · exact .inl (decide_eq_true hb)
  obtain ⟨z,_,rfl⟩ := (masses_mem _).mp hi'
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,he,hm⟩ := h.for_root hb hl hh
  exact .inr (List.any_eq_true.mpr ⟨_,hm,Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true ⟨rfl,rfl,rfl,rfl,rfl⟩,decide_eq_true he.symm⟩⟩)

theorem Horizontal.routed (h : Horizontal P Q T r s A b)
    (ht : b < (row T).rootMultiplicity t) (hl : lo ≤ s*(A+b)) (hh : s*(A+b) ≤ hi) :
    ∃ (H : Plane K) (z : K) (M B u v D c k : ℕ) (path : Route),
      Routed (translateX t P) (translateX t Q) H z r s A b M B u v D c k path ∧
      path.endpoint = (row T).rootMultiplicity t ∧
      track r s A b M B u v D c k path (masses (row T)) ∈ closedTracks lo hi := by
  obtain ⟨H,z,M,B,u,v,D,c,k,path,hb,he,hm⟩ := h.for_root ht hl hh
  exact ⟨H,z,M,B,u,v,D,c,k,path,hb,he,List.mem_filter.mpr ⟨hm,h.closed hl hh _ _ _ _ _ _ _ _⟩⟩

theorem MinBad.routed (h : MinBad P Q) (hl : lo ≤ Q.totalDegree) (hh : Q.totalDegree ≤ hi) :
    ∃ (U V H : Plane K) (z : K) (r s A b M B u v D c k : ℕ) (path : Route) (l : List ℕ),
      Routed U V H z r s A b M B u v D c k path ∧
      track r s A b M B u v D c k path l ∈ closedTracks lo hi ∧
      U.totalDegree = P.totalDegree ∧ V.totalDegree = Q.totalDegree := by
  obtain ⟨U,V,r,s,A,b,n,h₁,h₂⟩ := h.normal
  obtain ⟨T,ht⟩ := n.horizontal_data
  obtain ⟨t,hh'⟩ := ht.heavy
  rw [← h₂,n.data.right] at hl hh
  obtain ⟨H,z,M,B,u,v,D,c,k,path,hb,_,hm⟩ := ht.routed hh' hl hh
  exact ⟨_,_,H,z,r,s,A,b,M,B,u,v,D,c,k,path,_,hb,hm,
    hb.degrees.left.trans (n.data.left.symm.trans h₁),
    hb.degrees.right.trans (n.data.right.symm.trans h₂)⟩

end J2
