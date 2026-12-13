module

public import J2.Opposite.Cover
public import J2.Opposite.Rectangle
public import J2.Primitive.Test

/-! # Putting both rectangle bounds and the reverse GD tests in the sieve -/

@[expose] public section
namespace J2
namespace Sieve

def rectangle (A b : ℕ) : Bool :=
  decide (b+2*A.gcd b ≤ A ∧ A/A.gcd b+b ≤ A+1)

def Candidate.heights (w : Candidate) : List ℕ :=
  (List.range (w.g+1)).filter fun b =>
    heightTest w.g b w.shape.edge && rectangle (w.g-b) b

def Candidate.reverseBefore (w : Candidate) : List (ℕ × Opposite.Label) :=
  w.heights.flatMap fun b =>
    (Opposite.before (w.g-b) b w.shape.edge.D w.shape.edge.c).map (fun l => (b,l))

def Candidate.reverse (w : Candidate) : List (ℕ × Opposite.Label) :=
  w.reverseBefore.filter (fun l => l.2.test)

def gdCases (lo hi : ℕ) : List Candidate :=
  (rigidCases lo hi).filter (fun w => !w.reverse.isEmpty)

end Sieve

open Sieve Opposite
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H F : Plane K} {z a : K} {L : Polynomial K}
  {r s A b M B u v D c k p j w lo hi : ℕ}

theorem Branch.reverse_mem (h : Branch P Q H z (A+b) r s M B u v D c k)
    (n : Normal P Q r s A b) (e : Opposite.Edge P Q F r s A b p j w a)
    (o : Orbits (row F) L p ((row F).rootMultiplicity 0)) :
    (b,⟨p,j,w,(row F).rootMultiplicity 0,masses L⟩) ∈
      (⟨A+b,⟨r,s,⟨M,B,u,v,D,c,k⟩⟩⟩ : Candidate).reverse := by
  have hl := List.mem_filter.mp (e.mem h o)
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨b,?_,List.mem_map.mpr ⟨_,?_,rfl⟩⟩,hl.2⟩
  · apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (by dsimp; omega),Bool.and_eq_true_iff.mpr ⟨h.heightTest n,?_⟩⟩
    simp only [Nat.add_sub_cancel,Sieve.rectangle,decide_eq_true_eq]
    exact ⟨reduced_gap n,second_bound n⟩
  · simpa only [Nat.add_sub_cancel] using hl.1

/-- The label returned here is attached to an actual opposite edge of
the same polynomial, with an actual polynomial of orbit representatives. -/
theorem MinBad.gd_candidate (h : MinBad P Q) (hl : lo ≤ Q.totalDegree) (hh : Q.totalDegree ≤ hi) :
    ∃ U V H F : Plane K, ∃ (z a : K) (L : Polynomial K) (A b r s M B u v D c k p j w : ℕ),
      Branch U V H z (A+b) r s M B u v D c k ∧ Normal U V r s A b ∧
      Opposite.Edge U V F r s A b p j w a ∧
      Orbits (row F) L p ((row F).rootMultiplicity 0) ∧
      (⟨A+b,⟨r,s,⟨M,B,u,v,D,c,k⟩⟩⟩ : Candidate) ∈ gdCases lo hi ∧
      (b,⟨p,j,w,(row F).rootMultiplicity 0,masses L⟩) ∈
        (⟨A+b,⟨r,s,⟨M,B,u,v,D,c,k⟩⟩⟩ : Candidate).reverse ∧
      U.totalDegree = P.totalDegree ∧ V.totalDegree = Q.totalDegree := by
  obtain ⟨U,V,r,s,A,b,M₀,n,hu,hv⟩ := h.centered
  obtain ⟨H,z,M,B,u,v,D,c,k,hb⟩ := n.branch
  have hx := hb.candidate n.toNormal (hl.trans_eq hv.symm) (hv.trans_le hh)
  obtain ⟨a,F,p,j,w,e⟩ := exists_edge n.toNormal
  obtain ⟨L,o⟩ := e.orbits
  have hm := hb.reverse_mem n.toNormal e o
  refine ⟨U,V,H,F,z,a,L,A,b,r,s,M,B,u,v,D,c,k,p,j,w,hb,n.toNormal,e,o,
    List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hx,
      hb.chart.gridTree (grid_one _) (grid_one _) le_rfl⟩,hb.rigidTest⟩,?_⟩,hm,hu,hv⟩
  have nonempty {l : List (ℕ × Label)} {v} (h : v ∈ l) : (!l.isEmpty) = true := by
    cases l with
    | nil => contradiction
    | cons => rfl
  exact nonempty hm

theorem Branch.reverse_nonempty {g : ℕ}
    (h : Branch P Q H z g r s M B u v D c k)
    (n : Normal P Q r s A b) (hg : A+b = g) :
    (⟨g,⟨r,s,⟨M,B,u,v,D,c,k⟩⟩⟩ : Candidate).reverse ≠ [] := by
  subst g
  obtain ⟨a,F,p,j,w,e⟩ := exists_edge n
  obtain ⟨L,o⟩ := e.orbits
  exact List.ne_nil_of_mem (h.reverse_mem n e o)

/-- A uniform application to the three rectangles dropped through 200. -/
theorem Branch.excluded_rectangles {g : ℕ}
    (h : Branch P Q H z g r s M B u v D c k)
    (n : Normal P Q r s A b) (hg : A+b = g)
    (hw : (⟨g,⟨r,s,⟨M,B,u,v,D,c,k⟩⟩⟩ : Candidate) ∈
      [⟨48,3,4,28,16,2,1,4,1,12⟩,⟨63,2,3,35,21,7,4,7,3,5⟩,
        ⟨60,2,3,36,20,2,1,4,1,16⟩]) : False := by
  apply h.reverse_nonempty n hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with he|he|he <;> cases he <;> decide +kernel

end J2
