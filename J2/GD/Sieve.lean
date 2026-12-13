module

public import J2.GD.Positive.Labels
public import J2.Opposite.Sieve

/-! # Simultaneous forward and reverse tests on the same minimal counterexample -/

@[expose] public section
namespace J2
open Opposite Sieve

namespace Sieve

def supportCases (lo hi : ℕ) :=
  (gdCases lo hi).filter (fun w => !w.positive.isEmpty)

end Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H : Plane K} {z : K} {g r s M B u v D c k lo hi : ℕ}

theorem Branch.support (h : Branch P Q H z g r s M B u v D c k) :
    ∃ L κ, GD.Positions c D u ((M-B)/D) ((row H).rootMultiplicity 0) (row H) L κ ∧
      L.rootMultiplicity (z^u) = k ∧
      ((row H).rootMultiplicity 0,masses L) ∈ (Sieve.Edge.mk M B u v D c k).positive r s := by
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  exact ⟨L,κ,ho,hz,h.positive ho hz⟩

theorem Branch.positive_nonempty (h : Branch P Q H z g r s M B u v D c k) :
    (Sieve.Edge.mk M B u v D c k).positive r s ≠ [] := by
  obtain ⟨_,_,_,_,hm⟩ := h.support
  exact List.ne_nil_of_mem hm

/-- Both eliminations apply regardless of any other choices at the horizontal row. -/
theorem Branch.excluded_supports (h : Branch P Q H z g r s M B u v D c k)
    (hw : (⟨r,s,⟨M,B,u,v,D,c,k⟩⟩ : Sieve.Case) ∈
      [⟨2,3,36,12,4,1,12,3,8⟩,⟨2,3,36,12,7,2,12,5,4⟩]) : False := by
  apply h.positive_nonempty
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with he|he <;> cases he <;> decide +kernel

theorem MinBad.support_candidate (h : MinBad P Q) (hl : lo ≤ Q.totalDegree) (hh : Q.totalDegree ≤ hi) :
    ∃ U V H F : Plane K, ∃ (z a : K) (L κ T : Polynomial K) (A b r s M B u v D c k p j w : ℕ),
      Branch U V H z (A+b) r s M B u v D c k ∧ Normal U V r s A b ∧
      GD.Positions c D u ((M-B)/D) ((row H).rootMultiplicity 0) (row H) L κ ∧
      L.rootMultiplicity (z^u) = k ∧
      Opposite.Edge U V F r s A b p j w a ∧
      Orbits (row F) T p ((row F).rootMultiplicity 0) ∧
      (⟨A+b,⟨r,s,⟨M,B,u,v,D,c,k⟩⟩⟩ : Candidate) ∈ supportCases lo hi ∧
      ((row H).rootMultiplicity 0,masses L) ∈ (Sieve.Edge.mk M B u v D c k).positive r s ∧
      (b,⟨p,j,w,(row F).rootMultiplicity 0,masses T⟩) ∈
        (⟨A+b,⟨r,s,⟨M,B,u,v,D,c,k⟩⟩⟩ : Candidate).reverse ∧
      U.totalDegree = P.totalDegree ∧ V.totalDegree = Q.totalDegree := by
  obtain ⟨U,V,H,F,z,a,T,A,b,r,s,M,B,u,v,D,c,k,p,j,w,hb,hN,he,ht,hm,hr,hu,hv⟩ :=
    h.gd_candidate hl hh
  obtain ⟨L,κ,ho,hz,hs⟩ := hb.support
  refine ⟨U,V,H,F,z,a,L,κ,T,A,b,r,s,M,B,u,v,D,c,k,p,j,w,hb,hN,ho,hz,he,ht,
    List.mem_filter.mpr ⟨hm,?_⟩,hs,hr,hu,hv⟩
  simpa only [Bool.not_eq_true',List.isEmpty_eq_false_iff,Candidate.positive] using
    hb.positive_nonempty

end J2
