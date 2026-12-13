module

public import J2.Path.OtherCenters
public import J2.Eightfold.Horizontal

/-! # Screening complete horizontal rows of height nine -/

@[expose] public section
noncomputable section
namespace J2.Sieve

def nineRow (table : List Track) (lo hi r s A b : ℕ) :=
  decide (r = 2 ∧ s = 3 ∧ b = 9 ∧ lo ≤ 3*(A+9) ∧ 3*(A+9) ≤ hi ∧ 12+A < 12*(A/9)) &&
  (sites table 2 3 A 9).all fun t =>
    decide (t.1 = Edge.mk 24 9 3 1 3 2 8 ∧ 24 ≤ t.2.endpoint)

def Track.nine (t : Track) (table : List Track) (lo hi : ℕ) :=
  nineRow table lo hi t.candidate.shape.r t.candidate.shape.s
    (t.candidate.g-t.height) t.height

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} {r s A b lo hi : ℕ}

theorem nine_excludes (h : Normal P Q r s A b)
    (hc : nineRow (remaining lo hi) lo hi r s A b = true) : False := by
  simp only [nineRow,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  rcases hc with ⟨⟨rfl,rfl,rfl,hl,hh,hn⟩,hall⟩
  obtain ⟨T,ht⟩ := h.horizontal_data
  apply Eightfold.nine ht hn
  intro t hz
  obtain ⟨H,z,M,B,u,v,D,c,k,path,g,he,hm⟩ := ht.site hz hl hh
  obtain ⟨h₁,h₂⟩ := hall _ hm
  simp only [Edge.mk.injEq] at h₁
  rcases h₁ with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨he ▸ h₂,H,z,g.toBranch⟩

def afterNine (lo hi : ℕ) :=
  let table := remaining lo hi
  table.filter fun t => !t.nine table lo hi

theorem afterNine_complete (h : ∀ t ∈ afterNine lo hi, t.excluded K) :
    ∀ t ∈ closedTracks lo hi, t.excluded K := by
  apply remaining_complete
  intro t ht
  by_cases hn : t.nine (remaining lo hi) lo hi = true
  · intro g
    exact nine_excludes g.centered.toNormal hn
  exact h t (List.mem_filter.mpr ⟨ht,by simp [hn]⟩)

end J2.Sieve
