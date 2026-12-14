module

public import J2.Seventeen.Outside.Sample

/-! # Vanishing for the outer weights at most two fifths -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q R G : Plane K} {H : K[X]} {J z : K}
    {m a b i j k γ : ℕ} {w : Weight}

variable {M : ℕ → ℕ → K}

def FlatValues (M : ℕ → ℕ → K) : Prop :=
  M 7 2 = 0 ∧ M 7 1 = 0 ∧ M 8 4 = 0

def PairOrFlat (M : ℕ → ℕ → K) : Prop :=
  (∃ c : K, c ≠ 0 ∧ M 7 2 = c*M 6 0 ∧ M 8 5 = 2*c*M 7 3) ∨ FlatValues M

theorem PairOrFlat.short (ht : PairOrFlat M) (hp : Level (dir b a) P 42) (ha : a < b) :
    Patterns P M := by
  rcases ht with ht|⟨h₁,h₂,h₃⟩
  · exact .inl ht
  exact .inr ⟨h₁,h₂,0,by rw [h₃,zero_mul],by rw [below_one (m := 21) (by decide) hp ha,mul_zero]⟩

namespace Column
variable [CharZero K] [IsAlgClosed K] (h : Column m 4 P Q R H J) (t : Moments m 4 P Q M)
include h t

theorem light_face (hp : Level (dir b a) P (2*m)) (ha : 0 < a) (hb : 2*a ≤ b)
    (hl : 12*b < 2*m*a)
    (he : ∀ z : K, (3*(a:ℤ)-b)*(Seventeen.edge m P a b).rootMultiplicity z < ↑(2*m:ℕ)*a-12*(b:ℤ)) :
    FlatValues M := by
  have hh {i j : ℕ} (hi : i ≤ 9) (hj : j ≤ 14)
      (hw : ((j:ℤ)+1)*a-((i:ℤ)-6)*b ≤ 3*(a:ℤ)-b) : M i j = 0 := by
    by_contra hn
    obtain ⟨z,k,r⟩ := (t.sample a b i j).pole h hp (by omega) hl.le (by omega) hi hj hn
    have hs : (Seventeen.edge m P a b).rootMultiplicity z = k := by
      have eq : border (outside m P a b) = Seventeen.edge m P a b := hp.border_reindex _
      rw [← eq,r.order]
    have hv := he z
    rw [hs] at hv
    have := r.weight.trans (mul_le_mul_of_nonneg_right hw (Int.natCast_nonneg k))
    omega
  refine ⟨hh (by decide) (by decide) ?_,hh (by decide) (by decide) ?_,
    hh (by decide) (by decide) ?_⟩ <;> norm_num <;> omega

variable (hm : m = 21 ∨ m = 24)
include hm

theorem boundary (hp : Level (dir (cutoff m) 3) P (2*m)) : FlatValues M := by
  rcases hm with rfl|rfl
  · apply h.light_face t (a := 3) (b := 10) hp (by decide) (by decide) (by decide)
    intro z
    omega
  apply h.light_face t (a := 3) (b := 11) hp (by decide) (by decide) (by decide)
  intro z
  omega

theorem third (r : Frame m P 1 3) : FlatValues M := by
  apply h.light_face t r.level (by decide) (by decide) (by omega)
  intro z
  omega

theorem fifth (r : Frame m P 2 5) (hs : (Seventeen.edge m P 2 5).rootMultiplicity 0 < (2*m)) :
    FlatValues M := by
  apply h.light_face t r.level (by decide) (by decide) (by omega)
  intro z
  by_cases hz : z = 0
  · subst z
    have := r.mass hs
    omega
  have := r.orbit hz
  omega

end Column

end J2.Seventeen
