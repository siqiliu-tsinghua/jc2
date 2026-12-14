module

public import J2.Seventeen.Outside.Sample

/-! # Vanishing for the outer weights at most two fifths -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q R G : Plane K} {H : K[X]} {J z : K}
    {a b i j k γ : ℕ} {w : Weight}

variable {M : ℕ → ℕ → K}

theorem flat (hp : Level (dir b a) P 42) (ha : a < b)
    (h₁ : M 7 2 = 0) (h₂ : M 7 1 = 0) (h₃ : M 8 4 = 0) : Patterns P M :=
  Or.inr ⟨h₁,h₂,0,by rw [h₃,zero_mul],by rw [below_one hp ha,mul_zero]⟩

namespace Column
variable [CharZero K] [IsAlgClosed K] (h : Column 21 4 P Q R H J) (m : Moments 21 4 P Q M)
include h m

theorem light_face (hp : Level (dir b a) P 42) (ha : 0 < a) (hb : 2*a ≤ b)
    (hl : 2*b < 7*a)
    (he : ∀ z : K, (3*(a:ℤ)-b)*(Seventeen.edge P a b).rootMultiplicity z < 42*a-12*(b:ℤ)) :
    Patterns P M := by
  have hh {i j : ℕ} (hi : i ≤ 8) (hj : j ≤ 5)
      (hw : ((j:ℤ)+1)*a-((i:ℤ)-6)*b ≤ 3*(a:ℤ)-b) : M i j = 0 := by
    by_contra hn
    obtain ⟨z,k,r⟩ := (m.sample a b i j).pole h hp (by omega) hl.le (by omega) hi hj hn
    have hs : (Seventeen.edge P a b).rootMultiplicity z = k := by
      have eq : border (outside P a b) = Seventeen.edge P a b := hp.border_reindex _
      rw [← eq,r.order]
    have hv := he z
    rw [hs] at hv
    have := r.weight.trans (mul_le_mul_of_nonneg_right hw (Int.natCast_nonneg k))
    omega
  refine flat hp (by omega) (hh (by decide) (by decide) ?_) (hh (by decide) (by decide) ?_)
    (hh (by decide) (by decide) ?_) <;> norm_num <;> omega

theorem boundary (hp : Level (dir 10 3) P 42) : Patterns P M := by
  apply h.light_face m (a := 3) (b := 10) hp (by decide) (by decide) (by decide)
  intro z
  omega

theorem third (r : Frame P 1 3) : Patterns P M := by
  apply h.light_face m r.level (by decide) (by decide) (by decide)
  intro z
  omega

theorem fifth (r : Frame P 2 5) (hs : (Seventeen.edge P 2 5).rootMultiplicity 0 < 42) :
    Patterns P M := by
  apply h.light_face m r.level (by decide) (by decide) (by decide)
  intro z
  by_cases hz : z = 0
  · subst z
    have := r.mass hs
    omega
  have := r.orbit hz
  omega

end Column

end J2.Seventeen
