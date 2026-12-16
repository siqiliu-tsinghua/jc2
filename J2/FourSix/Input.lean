module

public import J2.FourSix.Obstruction
public import J2.FourSix.Reverse

/-! # The last degree-312 track gives a fourfold cover with a nonzero shear -/

@[expose] public section
noncomputable section
namespace J2.FourSix
open Polynomial Opposite Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H : Plane K} {z J : K} {f g : K[X]} {l : ℕ}

theorem down (h : Upper 52 78 1 9 P Q f g J) (hl : 1 ≤ l)
    (hp : Level (dir 1 (↑(l+1:ℕ))) P 52) (hm : MonoRow (dir 1 (↑(l+1:ℕ))) P 52) :
    Level (dir 1 l) P 52 := by
  refine advance hp hm h.mp (by simp) rfl (by simp) ?_
  intro a b h₁ h₂ h₃
  apply h.pure _ _ h₃
  · simp [blend]; omega
  · simp only [blend,dir_zero,dir_one,Nat.cast_one,Nat.cast_add]
    have : (1:ℤ) ≤ l := by omega
    nlinarith

theorem fixed (h : Upper 52 78 1 9 P Q f g J) (hg : Grid P 3 4 52)
    (hl : 1 ≤ l) (hu : l ≤ 4) (hp : Level (dir 1 l) P 52) :
    Level (dir 1 1) P 52 := by
  induction l,hl using Nat.le_induction with
  | base => exact hp
  | succ i hi ih =>
    obtain ⟨a,ha⟩ := h.pure (by simp) (by rw [dir_zero,dir_one]; omega) hp
    have hz : a = 0 := by
      by_contra hn
      have := IntegralAxis.aligned (p := 4) hg ha hn h.mp (by decide)
      omega
    obtain ⟨hb,hm⟩ := ha.translate hp (by simp) (n := i+1) (by simp)
    simp only [hz,shiftY,map_zero,zero_mul,add_zero,subst_id] at hb hm
    exact ih (by omega) (down h hi hb hm)

theorem enter (hf : Face 2 3 26 9 26 P Q f J) (h₀ : f.rootMultiplicity 0 = 2)
    (hm : ∀ z : K, z ≠ 0 → 0 < f.rootMultiplicity z → f.rootMultiplicity z = 6)
    (hp : Bound (inward 13 1) P (-52)) (hq : Bound (inward 13 1) Q (-78))
    (hg : Grid P 3 4 52) (hl : Level (dir 1 5) P 52) (ht : idx 260 0 ∈ P.support) :
    False := by
  have h := IntegralAxis.upper hf (by decide) (by omega) (by omega) (by decide)
  obtain ⟨a,ha⟩ := h.pure (by decide) (by decide) hl
  obtain ⟨hb,hc⟩ := ha.translate hl (by decide) (n := 5) (by decide)
  have hh := h.shift (by decide : 0 < 5) a
  have h₁ := fixed (l := 4) hh (hg.shift (by decide) a) (by decide) (by decide)
    (down hh (by decide : 1 ≤ 4) hb hc)
  have h₂ := hh.outer.1.bound_at hh.mp hh.lp hh.vertex
    (fun hz => hh.gn (by rw [← hh.second,hz,map_zero])) h₁
  have hn : a ≠ 0 := by
    intro hz
    simp only [hz,shiftY,map_zero,zero_mul,add_zero,subst_id] at h₁
    have := h₁ _ ht
    rw [wt_dir,idx_left,idx_right,dir_one] at this
    omega
  apply Frame.impossible (P := subst (x K) (shiftY 5 a) P) (Q := subst (x K) (shiftY 5 a) Q)
    (f := f) (b := a) (J := J)
  refine ⟨hf.shear a (by decide),h₀,hm,hn,h₁,h₂,?_,?_⟩
  · simpa [shiftY,subst_subst,add_assoc] using hp
  simpa [shiftY,subst_subst,add_assoc] using hq

theorem exclude (h : Routed P Q H z 2 3 78 26 78 26 13 4 26 9 6 ⟨78,26,[]⟩) : False := by
  obtain ⟨a,hp,ht⟩ := reverse h
  have g := shift_branch h.toBranch a
  obtain ⟨α,β,J,hα,_,hf⟩ := Cover.face_coordinates g
  obtain ⟨hs,hv⟩ := span g.leading_left.bound hp hα ht
  refine enter hf ?_ ?_ (Cover.original_bound g.leading_left.bound α)
    (Cover.original_bound g.leading_right.bound β)
    (IntegralAxis.grid g.leading_left.bound (by decide) α) hs hv
  · rw [GD.unit_order g.col_ne]
    have := g.col_zero
    omega
  obtain ⟨x,_,ht,hl⟩ := Cover.orbit g
  intro t hne ho
  by_cases he : t^4 = x^4
  · exact ht t he
  have := hl t hne he
  omega

end J2.FourSix
