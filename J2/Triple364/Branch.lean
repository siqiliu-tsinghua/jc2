module

public import J2.IntegralAxis.Fold
public import J2.Poles.Forced

/-! # The four common translations before slope 21/5 -/

@[expose] public section
noncomputable section
namespace J2.Triple364
open MvPolynomial Residue IntegralAxis TwoRoots
open scoped Classical

variable {K : Type*} [Field K] {P Q U V H W : Plane K} {f R : Polynomial K}
    {e p n k a b i m j l r s c : ℕ} {J z u t B D L : K}

def near (t B D L : K) (P : Plane K) :=
  subst (x K) (y K + C t*x K + C B*x K^2 + C D*x K^3 + C L*x K^4) P

theorem center_path (h : Shifts r s c k P Q U V) (ht : Tie U V r s k a b) (he : a ≤ 5*b) :
    ∃ t B D L, U = near t B D L P ∧ V = near t B D L Q := by
  induction h generalizing a b with
  | refl => exact ⟨0,0,0,0,by simp [near],by simp [near]⟩
  | @push A E F n z path h₀ _ H hz ih =>
    have hl := H.after h₀ hz ht
    have hn : n < 5 := Nat.lt_of_mul_lt_mul_left (hl.trans_le (he.trans_eq (mul_comm 5 b)))
    obtain ⟨t,B,D,L,h₁,h₂⟩ := ih h₀ (by omega)
    rw [h₁,h₂]
    have := h₀.ap
    rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega) with rfl|rfl|rfl|rfl
    · refine ⟨z+t,B,D,L,?_,?_⟩
      all_goals
        simp only [near,shiftY,subst_subst,map_add,map_mul,map_pow,subst_x,subst_y,subst_C]
        congr 2; ring
    · refine ⟨t,z+B,D,L,?_,?_⟩
      all_goals
        simp only [near,shiftY,subst_subst,map_add,map_mul,map_pow,subst_x,subst_y,subst_C]
        congr 2; ring
    · refine ⟨t,B,z+D,L,?_,?_⟩
      all_goals
        simp only [near,shiftY,subst_subst,map_add,map_mul,map_pow,subst_x,subst_y,subst_C]
        congr 2; ring
    refine ⟨t,B,D,z+L,?_,?_⟩
    all_goals
      simp only [near,shiftY,subst_subst,map_add,map_mul,map_pow,subst_x,subst_y,subst_C]
      congr 2; ring

theorem prepare [CharZero K] [IsAlgClosed K]
    (h : Branch P Q H z 52 5 7 39 13 13 4 13 9 3) :
    ∃ U V : Plane K, ∃ f : Polynomial K, ∃ J u t B D L : K,
      UnitFace 5 7 13 9 4 U V f J ∧ f.rootMultiplicity 0 = 1 ∧ u ≠ 0 ∧
      Tie (near t B D L (center u U)) (near t B D L (center u V)) 5 7 3 21 5 := by
  obtain ⟨U,V,J,g⟩ := unit h (γ := 17) rfl (by decide) (by decide) (by decide) (by decide)
  obtain ⟨ha,hb⟩ := Cover.positive_zero h
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 = 1 := by omega
  obtain ⟨u,hz,hr,_⟩ := Cover.orbit h
  obtain ⟨_,_,path,_,tie⟩ := (g.toFace.chart (hr u rfl) (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 21 5) (by decide)
  obtain ⟨t,B,D,L,rfl,rfl⟩ := center_path path tie (by decide)
  exact ⟨_,_,_,_,_,_,_,_,_,g,h₀,hz,tie⟩

end J2.Triple364
