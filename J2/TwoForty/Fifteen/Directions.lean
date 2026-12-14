module

public import J2.TwoForty.Fifteen.Sector
public import J2.Cluster.Forced

/-! # The common secondary slope one third on all five positive charts -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.Fifteen
open Residue Cluster MvPolynomial TwoRoots

variable {K : Type*} [Field K] {P Q H U V F G : Plane K} {r i e k : ℕ} {z : K}

variable [CharZero K] [IsAlgClosed K]

/-- Center the fourteenfold child. This covers all three choices for
the position of zero in the integral split. -/
theorem integral (g : Chart P Q 2 3 20 3 15) (t : Tie P Q 2 3 15 1 1)
    (u : Cut 2 3 20 3 15 1 1 5 2) (s : Split P Q H 2 3 15 1 1)
    (hz : (col H).rootMultiplicity z = 14) :
    Sector 0 2 (subst (x K) (shiftY 1 z) P) ∧ Sector 0 3 (subst (x K) (shiftY 1 z) Q) := by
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
  · apply sector (.inl rfl) (t.first.subst (bound_x _ _) hs)
    · exact (hx P 30).symm ▸ h.first
    exact (hx P 30).symm ▸ ht.first
  apply sector (.inl rfl) (t.second.subst (bound_x _ _) hs)
  · exact (hx Q 45).symm ▸ h.second
  exact (hx Q 45).symm ▸ ht.second

theorem quarter (g : Chart P Q 2 3 20 3 15) (t : Tie P Q 2 3 15 5 4)
    (u : Cut 2 3 20 3 15 5 4 5 7) (s : Split P Q H 2 3 15 5 4)
    (hz : (col H).rootMultiplicity 0 = 11) :
    Sector 1 2 P ∧ Sector 1 3 Q := by
  have h : Chart (focus 5 4 30 P) (focus 5 4 45 Q) 2 3 5 7 11 := by
    simpa [focus,centerFace,subst_id] using g.child t u s 0 hz (by decide)
  obtain ⟨U,V,path,_,ht⟩ := h.forced (a := 1) (b := 3)
    (by decide +kernel) (by decide) (by decide)
  obtain ⟨rfl,rfl⟩ := path.trivial h (by decide)
  exact ⟨sector (.inr (.inl rfl)) t.first h.first ht.first,
    sector (.inr (.inl rfl)) t.second h.second ht.second⟩

theorem tenth (g : Chart P Q 2 3 20 3 15) (t : Tie P Q 2 3 15 13 10)
    (u : Cut 2 3 20 3 15 13 10 5 17) (s : Split P Q H 2 3 15 13 10)
    (hz : (col H).rootMultiplicity 0 = 5) :
    Sector 3 2 P ∧ Sector 3 3 Q := by
  have h := g.child t u s 0 hz (by decide)
  obtain ⟨U,V,path,_,ht⟩ := h.forced_grid h.parent_index ((grid_one _).zero_child t.first)
    ((grid_one _).zero_child t.second) (by decide +kernel)
    (by decide : Nat.Coprime 1 3) (by decide)
  obtain ⟨rfl,rfl⟩ := path.trivial h (by decide)
  simp only [centerFace,map_zero,add_zero,subst_id] at h ht
  exact ⟨sector (.inr (.inr rfl)) t.first h.first ht.first,
    sector (.inr (.inr rfl)) t.second h.second ht.second⟩

open Opposite

omit [CharZero K] [IsAlgClosed K] in
theorem choices : live 2 3 20 3 15 0 1 15 =
    [⟨1,1,5,2,14,[1]⟩,⟨1,1,5,2,1,[14]⟩,⟨1,1,5,2,0,[14,1]⟩,
      ⟨5,4,5,7,11,[1]⟩,⟨13,10,5,17,5,[1]⟩] := by decide +kernel

theorem resolve (g : Chart P Q 2 3 20 3 15) :
    ∃ U V, Shifts 2 3 3 15 P Q U V ∧ Chart U V 2 3 20 3 15 ∧
      ∃ z : K, ∃ r, Sector r 2 (subst (x K) (shiftY 1 z) U) ∧
        Sector r 3 (subst (x K) (shiftY 1 z) V) := by
  obtain ⟨U,V,a,b,d,e,path,h,t,u,he|⟨hlt,H,s,hm⟩⟩ := g.resolve
  · exact absurd (h.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  refine ⟨U,V,path,h,?_⟩
  obtain ⟨L,ho,hL⟩ := Cluster.split h h.parent_index (grid_one _) (grid_one _) t u hlt s hm
  rw [choices] at hL
  simp only [List.mem_cons,Choice.mk.injEq,List.not_mem_nil,or_false] at hL
  rcases hL with ⟨rfl,rfl,rfl,rfl,h₀,_⟩|⟨rfl,rfl,rfl,rfl,_,hw⟩|⟨rfl,rfl,rfl,rfl,_,hw⟩|
    ⟨rfl,rfl,rfl,rfl,h₀,_⟩|⟨rfl,rfl,rfl,rfl,h₀,_⟩
  · exact ⟨0,0,integral h t u s h₀⟩
  · obtain ⟨x,_,hx⟩ := Cluster.realize (s.col_ne t.bp) ho (show 14 ∈ masses L by simp [hw])
    exact ⟨x,0,integral h t u s hx⟩
  · obtain ⟨x,_,hx⟩ := Cluster.realize (s.col_ne t.bp) ho (show 14 ∈ masses L by simp [hw])
    exact ⟨x,0,integral h t u s hx⟩
  · refine ⟨0,1,?_⟩
    simpa [shiftY,subst_id] using quarter h t u s h₀
  refine ⟨0,3,?_⟩
  simpa [shiftY,subst_id] using tenth h t u s h₀

end J2.TwoForty.Fifteen
