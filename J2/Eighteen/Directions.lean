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
    Sector 1 3 2 P ∧ Sector 1 3 3 Q ∧ entry P 46 0 ≠ 0 := by
  have h := g.child t u s 0 hz (by decide)
  obtain ⟨G,L,ht,_,s',h₀,_⟩ := six_split h ((grid_one _).zero_child t.first)
    ((grid_one _).zero_child t.second)
  obtain ⟨hm,_,⟨α,hα,hp⟩,_⟩ := s'.normalized ht
  have hn : ¬ (GD.unitLeading (col G)).IsRoot 0 := by
    rw [← Polynomial.rootMultiplicity_pos hm.ne_zero,GD.unit_order (s'.col_ne ht.bp),h₀]
    decide
  simp only [centerFace,map_zero,add_zero,subst_id] at h ht hp
  refine ⟨sector (.inr (.inl ⟨rfl,rfl⟩)) t.first h.first ht.first,
    sector (.inr (.inl ⟨rfl,rfl⟩)) t.second h.second ht.second,?_⟩
  have h₁ : entry (focus 5 4 36 P) 4 0 = entry P 46 0 :=
    t.first.dir_entry (by decide) (by decide)
  have h₂ : entry (focus 1 3 12 (focus 5 4 36 P)) 0 0 = entry (focus 5 4 36 P) 4 0 :=
    ht.first.dir_entry (by decide) (by decide)
  change border (focus 1 3 12 (focus 5 4 36 P)) = _ at hp
  rw [← h₁,← h₂,entry,← border_coeff,hp,Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow]
  exact mul_ne_zero hα (pow_ne_zero _ hn)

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
