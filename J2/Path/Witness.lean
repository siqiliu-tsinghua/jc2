module

public import J2.Path.Marks

/-! # Actual polynomial witnesses for every entry forced by a heavy horizontal point -/

@[expose] public section
noncomputable section
namespace J2
open Opposite Sieve

variable {K : Type*} [Field K] {P Q T H : Plane K} {z t : K}
  {r s A b M B u v D c k lo hi : ℕ} {path : Route} {l : List ℕ}

def Sieve.track (r s A b M B u v D c k : ℕ) (path : Route) (l : List ℕ) : Track :=
  ⟨⟨A+b,r,s,M,B,u,v,D,c,k⟩,b,path,l⟩

/-- No equation on root positions is lost on passing from a side to its label. -/
structure Routed (P Q H : Plane K) (z : K) (r s A b M B u v D c k : ℕ) (path : Route) : Prop
    extends Branch P Q H z (A+b) r s M B u v D c k where
  centered : Centered P Q r s A b path.endpoint
  legs : ∃ i j, RouteProof P Q r s (A+b) (Sieve.Edge.mk M B u v D c k).vertex
    ⟨path.endpoint,b,i,j,path.step⟩ path.sides
  forward : ∃ L κ, GD.Positions c D u ((M-B)/D) ((row H).rootMultiplicity 0) (row H) L κ ∧
    L.rootMultiplicity (z^u) = k ∧ ((row H).rootMultiplicity 0,masses L) ∈
      (Sieve.Edge.mk M B u v D c k).corners r s
  reverse : ∃ (F : Plane K) (a : K) (G : Polynomial K) (p j w : ℕ),
    Opposite.Edge P Q F r s A b p j w a ∧ Orbits (row F) G p ((row F).rootMultiplicity 0) ∧
    (⟨p,j,w,(row F).rootMultiplicity 0,masses G⟩ : Label) ∈ Opposite.marks A b path.step 1

variable [CharZero K] [IsAlgClosed K]

theorem Branch.corner_mem (h : Branch P Q H z (A+b) r s M B u v D c k)
    (hn : Normal P Q r s A b) (hl : lo ≤ s*(A+b)) (hh : s*(A+b) ≤ hi) :
    (⟨A+b,r,s,M,B,u,v,D,c,k⟩ : Candidate) ∈ cornerCases lo hi ∧
      b ∈ (⟨A+b,r,s,M,B,u,v,D,c,k⟩ : Candidate).heights := by
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hd := h.candidate hn (hl.trans_eq h.degrees.right.symm) (h.degrees.right.trans_le hh)
  refine ⟨List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_filter.mpr
    ⟨List.mem_filter.mpr ⟨hd,h.chart.gridTree (grid_one _) (grid_one _) le_rfl⟩,h.rigidTest⟩,?_⟩,
    list_has (h.corners ho hz)⟩,?_⟩
  · simpa only [Bool.not_eq_true',List.isEmpty_eq_false_iff] using h.reverse_nonempty hn rfl
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (by dsimp; omega),
    Bool.and_eq_true_iff.mpr ⟨h.heightTest hn,?_⟩⟩
  simp only [Nat.add_sub_cancel,Sieve.rectangle,decide_eq_true_eq]
  exact ⟨reduced_gap hn,second_bound hn⟩

theorem Horizontal.for_root (h : Horizontal P Q T r s A b)
    (ht : b < (row T).rootMultiplicity t) (hl : lo ≤ s*(A+b)) (hh : s*(A+b) ≤ hi) :
    ∃ (H : Plane K) (z : K) (M B u v D c k : ℕ) (path : Route),
      Routed (translateX t P) (translateX t Q) H z r s A b M B u v D c k path ∧
      path.endpoint = (row T).rootMultiplicity t ∧
      track r s A b M B u v D c k path (masses (row T)) ∈ tracks lo hi := by
  have hn := h.at_heavy ht
  obtain ⟨H,z,M,B,u,v,D,c,k,i,j,d,sides,hb,hj,_,hd,hp⟩ := hn.route
  obtain ⟨L,κ,ho,hz⟩ := hb.positions
  obtain ⟨a,F,p,k',w,he⟩ := exists_edge hn.toNormal
  obtain ⟨G,hG⟩ := he.orbits
  have hm := hd.marks hb.minimal.keller hb.degrees.left_pos he hG
  have hr := hp.cover hn.le (hd.horizontal hj h).1 le_rfl
  obtain ⟨hc,hb'⟩ := hb.corner_mem hn.toNormal hl hh
  let path : Route := ⟨(row T).rootMultiplicity t,d,sides⟩
  refine ⟨H,z,M,B,u,v,D,c,k,path,⟨hb,hn,⟨i,j,hp⟩,⟨L,κ,ho,hz,hb.corners ho hz⟩,
    ⟨F,a,G,p,k',w,he,hG,hm⟩⟩,rfl,?_⟩
  apply mem_tracks (m := ⟨p,k',w,(row F).rootMultiplicity 0,masses G⟩) hc hb'
  · simpa only [Candidate.routes,Sieve.Edge.vertex,path,Nat.add_sub_cancel] using hr
  · simpa only [Nat.add_sub_cancel] using hd.centred hj h ht
  · simpa only [Nat.add_sub_cancel] using hm

end J2
