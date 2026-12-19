module

public import J2.ThreeEightyFour.AtlasReverse

/-! # Nonzero shift and the two bounds after the reverse change -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open MvPolynomial Opposite Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z J : K} {f g : Polynomial K} {l c u v k : ℕ}

open TwentyEightEnd (Side)
theorem down (h : Upper 64 96 1 c P Q f g J) (hl : 1 ≤ l)
    (hp : Level (dir 1 (↑(l+1:ℕ))) P 64) (hm : MonoRow (dir 1 (↑(l+1:ℕ))) P 64) :
    Level (dir 1 l) P 64 := by
  refine advance hp hm h.mp (by simp) rfl (by simp) ?_
  intro a b h₁ h₂ h₃
  apply h.pure _ _ h₃
  · simp [blend]; omega
  · simp only [blend,dir_zero,dir_one,Nat.cast_one,Nat.cast_add]
    have : (1:ℤ) ≤ l := by omega
    nlinarith

theorem fixed (h : Upper 64 96 1 c P Q f g J) (hg : Grid P 1 2 64)
    (hl : 1 ≤ l) (hu : l ≤ 2) (hp : Level (dir 1 l) P 64) :
    Level (dir 1 1) P 64 := by
  induction l,hl using Nat.le_induction with
  | base => exact hp
  | succ i hi ih =>
    obtain ⟨a,ha⟩ := h.pure (by simp) (by rw [dir_zero,dir_one]; omega) hp
    have hz : a = 0 := by
      by_contra hn
      have := IntegralAxis.aligned (p := 2) hg ha hn h.mp (by decide)
      omega
    obtain ⟨hb,hm⟩ := ha.translate hp (by simp) (n := i+1) (by simp)
    simp only [hz,shiftY,map_zero,zero_mul,add_zero,subst_id] at hb hm
    exact ih (by omega) (down h hi hb hm)


structure Data (u v c : ℕ) (P Q : Plane K) (f : Polynomial K) (b J : K) : Prop where
  face : Face 2 3 32 c 32 P Q f J
  bn : b ≠ 0
  left : Side u v 64 b P
  right : Side u v 96 b Q

theorem lower (h : Face 2 3 32 c 32 P Q f J)
    (hv : v = 1 ∨ v = 2) (hc : c = 3 ∨ c = 5)
    (ht : 0 < f.rootMultiplicity 0) (hz : f.rootMultiplicity 0 < 32)
    (h₁ : Bound (inward u 1) P (-64)) (h₂ : Bound (inward u 1) Q (-96))
    (g₁ : Grid P (v-1) v 64) (g₂ : Grid Q (v-1) v 96)
    (hp : Level (dir 1 (↑(v+1:ℕ))) P 64) (hx : idx (64*(v+1)) 0 ∈ P.support) :
    ∃ U V b, Data u v c U V f b J := by
  have he := IntegralAxis.upper h (by omega) ht hz (by rcases hc with rfl|rfl <;> decide)
  obtain ⟨b,hb⟩ := he.pure (by simp) (by rw [dir_zero,dir_one]; omega) hp
  obtain ⟨hs,hr⟩ := hb.translate hp (by simp) (n := v+1) (by simp)
  have hh := he.shift (by omega : 0 < v+1) b
  have hd : v ∣ v+1+(v-1) := by rcases hv with rfl|rfl <;> decide
  have ht := down hh (by omega : 1 ≤ v) hs hr
  have hl : Level (dir 1 1) (subst (x K) (shiftY (v+1) b) P) 64 := by
    rcases hv with rfl|rfl
    · exact ht
    exact fixed hh (g₁.shift hd b) (by decide) le_rfl ht
  have ht' := hh.outer.1.bound_at hh.mp hh.lp hh.vertex
    (fun hz => hh.gn (by rw [← hh.second,hz,map_zero])) hl
  have hn : b ≠ 0 := by
    intro hz
    simp only [hz,shiftY,map_zero,zero_mul,add_zero,subst_id] at hl
    have := hl _ hx
    rw [wt_dir,idx_left,idx_right,dir_one] at this
    omega
  refine ⟨_,_,_,h.shear b (by omega : 0 < v+1),hn,⟨hl,?_,g₁.shift hd b⟩,ht',?_,g₂.shift hd b⟩
  · simpa [shiftY,subst_subst,add_assoc] using h₁
  simpa [shiftY,subst_subst,add_assoc] using h₂

theorem input (h : Routed P Q H z 2 3 96 32 96 32 u v 32 c k ⟨96,32,[]⟩)
    (hv : v = 1 ∨ v = 2) (hu : u = 3*v+1) (hc : c = 3 ∨ c = 5) :
    ∃ U V b J, Data u v c U V (GD.unitLeading (col H)) b J := by
  obtain ⟨a,hp,ht⟩ := reverse h
  have g := shift_branch h.toBranch a
  obtain ⟨α,β,J,hα,_,hf⟩ := Cover.face_coordinates g
  obtain ⟨hs,hx⟩ := span hv hu g.leading_left.bound hp hα ht
  have hd : v ∣ u+(v-1) := by subst u; rcases hv with rfl|rfl <;> decide
  have hd' : 0 < (col H).rootMultiplicity 0 ∧ (col H).rootMultiplicity 0 < 32 := by
    have := g.col_zero
    subst u
    rcases hv with rfl|rfl <;> rcases hc with rfl|rfl <;> omega
  rw [← GD.unit_order g.col_ne] at hd'
  obtain ⟨U,V,b,ht'⟩ := lower hf hv hc hd'.1 hd'.2 (Cover.original_bound g.leading_left.bound α)
    (Cover.original_bound g.leading_right.bound β)
    (IntegralAxis.grid g.leading_left.bound hd α) (IntegralAxis.grid g.leading_right.bound hd β) hs hx
  exact ⟨U,V,b,J,ht'⟩

end J2.ThreeEightyFour.Atlas
