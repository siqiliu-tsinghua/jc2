module

public import J2.Eighteen.Sector
public import J2.Eighteen.Swap
public import J2.Eighteen.Integral
public import J2.Eighteen.Thirteen

/-! # The common secondary slope one third on all five positive charts -/

@[expose] public section
noncomputable section
namespace J2.Eighteen
open Residue Cluster MvPolynomial TwoRoots

variable {K : Type*} [Field K] {P Q H U V F G : Plane K} {r i e k : ℕ} {z : K}

variable [CharZero K] [IsAlgClosed K]

/-- Center the seventeenfold child. This covers all three choices for
the position of zero in the integral split. -/
theorem axis_sector (g : Chart P Q 2 3 24 3 18) (t : Tie P Q 2 3 18 1 1)
    (u : Cut 2 3 24 3 18 1 1 6 2) (s : Split P Q H 2 3 18 1 1)
    (hz : (col H).rootMultiplicity z = 17) :
    Sector 0 1 2 (subst (x K) (shiftY 1 z) P) ∧ Sector 0 1 3 (subst (x K) (shiftY 1 z) Q) := by
  have h := g.child t u s z hz (by decide)
  obtain ⟨U,V,path,_,ht⟩ := h.forced (a := 1) (b := 3)
    (by decide +kernel) (by decide) (by decide)
  obtain ⟨rfl,rfl⟩ := path.trivial h (by decide)
  have hx (W : Plane K) (k : ℕ) :
      focus 1 1 k (subst (x K) (shiftY 1 z) W) =
        centerFace (inward 1 1) (-((↑(1:ℕ):ℤ)*k)) 1 z W := by
    exact reindex_shear (by decide) W z _
  have hs := bound_shiftY (K := K) (w := inward 1 1) (n := 1) (by decide) z
  constructor
  · apply sector (.inl ⟨rfl,rfl⟩) (t.first.subst (bound_x _ _) hs)
    · exact (hx P 36).symm ▸ h.first
    exact (hx P 36).symm ▸ ht.first
  apply sector (.inl ⟨rfl,rfl⟩) (t.second.subst (bound_x _ _) hs)
  · exact (hx Q 54).symm ▸ h.second
  exact (hx Q 54).symm ▸ ht.second

theorem quarter_sector (g : Chart P Q 2 3 24 3 18) (t : Tie P Q 2 3 18 5 4)
    (u : Cut 2 3 24 3 18 5 4 6 7) (s : Split P Q H 2 3 18 5 4)
    (hz : (col H).rootMultiplicity 0 = 6) :
    Sector 1 3 2 P ∧ Sector 1 3 3 Q := by
  have h := g.child t u s 0 hz (by decide)
  obtain ⟨_,_,ht,_⟩ := six_split h ((grid_one _).zero_child t.first)
    ((grid_one _).zero_child t.second)
  simp only [centerFace,map_zero,add_zero,subst_id] at h ht
  exact ⟨sector (.inr (.inl ⟨rfl,rfl⟩)) t.first h.first ht.first,
    sector (.inr (.inl ⟨rfl,rfl⟩)) t.second h.second ht.second⟩

omit [CharZero K] [IsAlgClosed K] in
private theorem fixed (h : Chart P Q 2 3 6 22 5) (path : Shifts 2 3 22 5 P Q U V) :
    U = P ∧ V = Q := by
  induction path with
  | refl => exact ⟨rfl,rfl⟩
  | push _ t _ _ _ ih =>
    obtain ⟨rfl,rfl⟩ := ih
    obtain ⟨d,e,u⟩ := h.cut t
    have := u.weight
    have := u.source
    have := u.bound
    have := t.ap
    omega

theorem last_sector (g : Chart P Q 2 3 24 3 18) (t : Tie P Q 2 3 18 17 13)
    (u : Cut 2 3 24 3 18 17 13 6 22) (s : Split P Q H 2 3 18 17 13)
    (hz : (col H).rootMultiplicity 0 = 5) :
    Sector 4 1 2 P ∧ Sector 4 1 3 Q := by
  have h : Chart (focus 17 13 36 P) (focus 17 13 54 Q) 2 3 6 22 5 := by
    simpa [focus,centerFace,subst_id] using g.child t u s 0 hz (by decide)
  obtain ⟨U,V,path,_,ht⟩ := h.forced (a := 1) (b := 3)
    (by decide +kernel) (by decide) (by decide)
  obtain ⟨rfl,rfl⟩ := fixed h path
  exact ⟨sector (.inr (.inr ⟨rfl,rfl⟩)) t.first h.first ht.first,
    sector (.inr (.inr ⟨rfl,rfl⟩)) t.second h.second ht.second⟩

open Opposite

omit [CharZero K] [IsAlgClosed K] in
theorem choices : live 2 3 24 3 18 0 1 18 =
    [⟨1,1,6,2,17,[1]⟩,⟨1,1,6,2,1,[17]⟩,⟨1,1,6,2,0,[17,1]⟩,
      ⟨1,2,30,5,0,[9]⟩,⟨5,4,6,7,6,[3]⟩,⟨17,13,6,22,5,[1]⟩] := by decide +kernel

end J2.Eighteen
