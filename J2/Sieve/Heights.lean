module

public import J2.Transfer.Horizontal
public import J2.Sieve.Search

/-! # Filtering the degree and possible heights of a surviving crossing -/

@[expose] public section
namespace J2

namespace Sieve

structure Candidate where
  g : ℕ
  shape : Case
  deriving DecidableEq, Repr

def heightTest (g b : ℕ) (w : Edge) : Bool :=
  let A := g-b
  decide (w.B ≤ b ∧ b < A ∧ w.u*b ≤ w.D+w.v*A ∧ w.D ∣ w.c*b) &&
    (decide (b ≠ w.B ∨ A = w.M) ||
      (decide (b ∣ A) && someUpTo A (fun t => decide (w.D ∣ w.c*t ∧ ¬ b ∣ t))))

def assign (lo hi : ℕ) (w : Case) : List Candidate :=
  over (hi/w.s) fun g =>
    if lo ≤ w.s*g ∧ w.edge.M+w.edge.B ≤ g ∧ w.edge.D ∣ w.edge.c*g ∧
        someUpTo g (fun b => heightTest g b w.edge) then [⟨g,w⟩] else []

def casesBetween (lo hi : ℕ) := (search hi).flatMap (assign lo hi)

end Sieve

open Sieve
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H : Plane K} {z : K} {A b r s M B u v D c k lo hi : ℕ}

theorem Branch.heightTest (h : Branch P Q H z (A+b) r s M B u v D c k)
    (w : Normal P Q r s A b) : Sieve.heightTest (A+b) b ⟨M,B,u,v,D,c,k⟩ = true := by
  simp only [Sieve.heightTest,Nat.add_sub_cancel,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  refine ⟨⟨h.height_le w,w.gt,h.slope_le w,h.height_dvd w⟩,?_⟩
  by_cases hb : b = B
  · subst b
    by_cases he : A = M
    · exact .inl (.inr he)
    by_cases hv : B ∣ A
    · have ht : ∃ t ≤ A, D ∣ c*t ∧ ¬B ∣ t := by
        by_contra! h₀
        exact he (h.last_vertex w fun _ => h₀)
      obtain ⟨t,ht,h₁,h₂⟩ := ht
      exact .inr ⟨hv,someUpTo_of ht (decide_eq_true ⟨h₁,h₂⟩)⟩
    · exact (he (h.last_vertex w fun d => (hv d).elim)).elim
  · exact .inl (.inl hb)

theorem Branch.candidate (h : Branch P Q H z (A+b) r s M B u v D c k)
    (w : Normal P Q r s A b) (hl : lo ≤ Q.totalDegree) (hh : Q.totalDegree ≤ hi) :
    (⟨A+b,⟨r,s,⟨M,B,u,v,D,c,k⟩⟩⟩ : Candidate) ∈ casesBetween lo hi := by
  refine List.mem_flatMap.mpr ⟨_,h.mem hh,?_⟩
  rw [h.degrees.right] at hl hh
  have ht := h.heightTest w
  refine mem_over ((Nat.le_div_iff_mul_le h.degrees.right_pos).mpr
    (show (A+b)*s ≤ hi by rwa [mul_comm])) ?_
  rw [ite_eq_left ⟨hl,h.edge.limit,h.step_gcd,someUpTo_of (Nat.le_add_left _ _) ht⟩]
  exact List.mem_singleton.mpr rfl

theorem MinBad.candidate (h : MinBad P Q) (hl : lo ≤ Q.totalDegree) (hh : Q.totalDegree ≤ hi) :
    ∃ F G H : Plane K, ∃ (z : K) (g r s M B u v D c k : ℕ),
      Branch F G H z g r s M B u v D c k ∧
      (⟨g,⟨r,s,⟨M,B,u,v,D,c,k⟩⟩⟩ : Candidate) ∈ casesBetween lo hi ∧
      F.totalDegree = P.totalDegree ∧ G.totalDegree = Q.totalDegree := by
  obtain ⟨F,G,r,s,A,b,M₀,w,hf,hg⟩ := h.centered
  obtain ⟨H,z,M,B,u,v,D,c,k,hb⟩ := w.branch
  exact ⟨F,G,H,z,A+b,r,s,M,B,u,v,D,c,k,hb,
    hb.candidate w.toNormal (hl.trans_eq hg.symm) (hg.trans_le hh),hf,hg⟩

end J2
