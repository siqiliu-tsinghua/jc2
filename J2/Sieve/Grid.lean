module

public import J2.Sieve.Heights
public import J2.Local.GridTree

/-! # Screening crossings by all inherited grid constraints -/

@[expose] public section
namespace J2

namespace Sieve

def Candidate.grid (w : Candidate) : Bool :=
  let e := w.shape.edge
  gridTree w.shape.r w.shape.s e.k e.D e.c 0 1 e.k

def gridCases (lo hi : ℕ) := (casesBetween lo hi).filter Candidate.grid

end Sieve

open Sieve
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q : Plane K} {lo hi : ℕ}

theorem MinBad.grid_candidate (h : MinBad P Q) (hl : lo ≤ Q.totalDegree) (hh : Q.totalDegree ≤ hi) :
    ∃ F G H : Plane K, ∃ (z : K) (g r s M B u v D c k : ℕ),
      Branch F G H z g r s M B u v D c k ∧
      (⟨g,⟨r,s,⟨M,B,u,v,D,c,k⟩⟩⟩ : Candidate) ∈ gridCases lo hi ∧
      F.totalDegree = P.totalDegree ∧ G.totalDegree = Q.totalDegree := by
  obtain ⟨F,G,H,z,g,r,s,M,B,u,v,D,c,k,hb,hw,hf,hg⟩ := h.candidate hl hh
  exact ⟨F,G,H,z,g,r,s,M,B,u,v,D,c,k,hb,
    List.mem_filter.mpr ⟨hw,hb.chart.gridTree (grid_one _) (grid_one _) le_rfl⟩,hf,hg⟩

end J2
