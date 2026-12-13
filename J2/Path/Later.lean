module

public import J2.Path.Last
public import J2.Direct.Later
public import J2.OneSeventyFive.Doubles
public import J2.OneNinetySix.Double
public import J2.TwoRoots.End
public import J2.Approx.DoubleTest

/-! # Applying branch exclusions before enumerating the remaining tracks -/

@[expose] public section
namespace J2.Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- The two-root argument only needs a step test and the absence of a child.
The other tests recognize the double and direct triple families. -/
def known (g r s M B u v D c k : ℕ) : Bool :=
  (decide (r = 2 ∧ s = 3 ∧ B = D ∧ u = 4 ∧ v = 1 ∧ c = 3 ∧ g = 4*D ∧
    D+1 = 4*((D+1)/4) ∧ k+1 = 3*((D+1)/4) ∧ (2*D).Coprime 3) &&
      !children 2 3 D 3 k (survives 2 3 k)) ||
  decide (g = 25 ∧ M = 20 ∧ B = 5 ∧ u = 5 ∧ v = 1 ∧ D = 5 ∧ c = 4 ∧ k = 2 ∧ s+1 = r*2) ||
  decide (g = 16 ∧ M = 12 ∧ B = 4 ∧ u = 4 ∧ v = 1 ∧ D = 4 ∧ c = 3 ∧ k = 3 ∧
    ((r = 9 ∧ s = 13) ∨ (r = 11 ∧ s = 16))) ||
  (decide (r = 2 ∧ s = 3 ∧ B = D ∧ k = 2) && doubleTest g M D u v c ((5*D-c)/3)) ||
  decide (g = 28 ∧ M = 21 ∧ B = 7 ∧ u = 7 ∧ v = 2 ∧ D = 7 ∧ c = 5 ∧ k = 2 ∧ s+1 = r*2)

theorem known_excludes {P Q H : Plane K} {z : K} {g r s M B u v D c k : ℕ}
    (h : Branch P Q H z g r s M B u v D c k) (ht : known g r s M B u v D c k = true) :
    False := by
  simp only [known,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ht
  rcases ht with (((⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,hd,hk,hc⟩,he⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hs⟩) |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hr⟩) | ⟨⟨rfl,rfl,rfl,rfl⟩,he⟩) |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hs⟩
  · apply TwoRoots.exclude h hd hk rfl _ he
    intro i _ hi
    exact hc.dvd_of_dvd_mul_left (by exact_mod_cast hi)
  · exact OneSeventyFive.family h hs
  · rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Direct.Four.exclude h
    · exact Direct.Five.exclude h
  · exact h.no_doubles he
  · exact OneNinetySix.double_family h hs

def Track.known (t : Track) : Bool :=
  let w := t.candidate.shape
  let a := w.edge
  Sieve.known (t.candidate.g-t.height+t.height) w.r w.s a.M a.B a.u a.v a.D a.c a.k

def remaining (lo hi : ℕ) :=
  (closedTracks lo hi).filter fun t => !t.known && !t.axisMarks.isEmpty

theorem remaining_complete {lo hi : ℕ}
    (h : ∀ t ∈ remaining lo hi, t.excluded K) :
    ∀ t ∈ closedTracks lo hi, t.excluded K := by
  intro t ht
  by_cases hk : t.known = true
  · intro g
    exact known_excludes g.toBranch hk
  by_cases ha : t.axisMarks = []
  · exact Track.axis_excluded ha
  exact h t (List.mem_filter.mpr ⟨ht,by simp [hk,ha]⟩)

end J2.Sieve
