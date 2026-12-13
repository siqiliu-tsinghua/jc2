module

public import J2.Sixfold.Bounds

/-! # The three sets of simultaneous support inequalities -/

@[expose] public section
noncomputable section
namespace J2.Sixfold
open MvPolynomial Residue OneForty

variable {K : Type*} [Field K] {P Q : Plane K} {a : K}

def Profile (P Q : Plane K) (a : K) : Prop :=
  (∃ t u, First (near a t u P) 2 ∧ First (near a t u Q) 3) ∨
  (∃ t u v, u ≠ v ∧ Second (near a t u P) 2 ∧ Second (near a t u Q) 3 ∧
    Second (near a t v P) 2 ∧ Second (near a t v Q) 3) ∨
  (∃ t u, Third (near a t u P) 2 ∧ Third (near a t u Q) 3)

theorem at_center (a t u : K) (P : Plane K) :
    near 0 t u (center a P) = near a t u P := by
  simp only [near,center,subst_subst,map_add,subst_x,subst_y,subst_C,map_zero]
  congr 2
  ring

theorem at_line (a t u : K) (P : Plane K) :
    near 0 0 u (subst (x K) (shiftY 1 t) (center a P)) = near a t u P := by
  simp only [near,center,shiftY,subst_subst,map_add,map_mul,map_pow,subst_x,subst_y,subst_C,map_zero]
  congr 2
  ring

theorem profile [CharZero K] [IsAlgClosed K]
    (h : Chart (center a P) (center a Q) 2 3 14 5 6) : Profile P Q a := by
  obtain ⟨U,V,path,⟨t,z,hz⟩|⟨t,z,w,hne,hz,hw⟩|⟨t,h₀,_⟩⟩ := casesOf h
  · obtain ⟨rfl,rfl⟩ := same path t (by decide)
    obtain ⟨u,h',t'⟩ := five hz
    left
    refine ⟨z,u,?_⟩
    rw [← at_center,← at_center a z u Q]
    exact ⟨first t.first h'.first t'.first,first t.second h'.second t'.second⟩
  · obtain ⟨v,rfl,rfl⟩ := linear path t (by decide)
    right; left
    refine ⟨v,z,w,hne,?_⟩
    simp only [← at_line a v]
    exact ⟨second t.first (three hz).first,second t.second (three hz).second,
      second t.first (three hw).first,second t.second (three hw).second⟩
  · obtain ⟨z,w,rfl,rfl⟩ := quadratic path t (by decide)
    have t' := single h₀ ((grid_one _).zero_child t.first)
    right; right
    refine ⟨z,w,?_⟩
    rw [← at_center,← at_center a z w Q]
    exact ⟨third t.first h₀.first t'.first,third t.second h₀.second t'.second⟩

end J2.Sixfold
