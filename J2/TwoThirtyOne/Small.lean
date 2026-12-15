module

public import J2.TwoThirtyOne.Split

/-! # The quartic moment on the remaining exterior faces -/

@[expose] public section
noncomputable section
namespace J2.TwoThirtyOne
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
    {f : Polynomial K} {J z : K}

theorem small (h : Data 2 7 3 2 9 1 P Q R f J) (hz : f.rootMultiplicity 0 = 4)
    (hp : Level (dir 3 2) P 18) : Test P Q := by
  have ho := (h.outer_orders (by decide) (by decide) (by decide) (z := 0)
    (by omega) (by omega)).2
  have hu := ho.half_of_triple rfl hp h.equation h.jn (by decide : 0 < 2) rfl
  rcases ho.endpoint (k := 2) (by decide) rfl hu with h₀|h₀
  · have hm := zero_mono hu ho.vertex (by decide) (by decide) (by simpa using h₀)
    have hh := ho.third_of_half rfl hu hm
    refine ⟨0,0,?_⟩
    intro S s
    have hG : Level (dir 3 1) (weight (0:K) 0) 4 := by
      simp only [weight,map_zero,zero_mul,sub_zero,add_zero]
      exact (quad_level 3).mul (quad_level 3)
    exact h.table.weighted_kill (a := 1) (b := 3) (p := 3) (j := 4)
      s h.source (by decide) (L := 12) (H := 42) rfl rfl (by decide)
      (weight_level 0 0) hG hh (by decide) (u := 2) rfl (by decide) (by decide)
      (d := 9) rfl (l := 125) rfl (by decide) (by decide) (k := 0) rfl (.inl (by decide))
  obtain ⟨a,_,_,hs⟩ := ho.one_orbit (p := 2) (by decide) (by decide : 0 < 6) rfl hu h₀
  refine ⟨0,-a^2,?_⟩
  intro S s
  apply h.table.weighted_kill (a := 1) (b := 2) (p := 3) (j := 4)
    s h.source (by decide) (L := 12) (H := 42) rfl rfl (by decide)
    (weight_level 0 _) (weight_second _) hu (by decide) (u := 1) rfl (by decide)
    (by decide) (d := 9) rfl (l := 67) rfl (by decide) (by decide) (k := 6) rfl
  refine .inr ⟨by decide,fun t => ?_⟩
  change (faceCol (dir 2 1) 18 P).rootMultiplicity t ≤ 6 ∧
    ((faceCol (dir 2 1) 18 P).rootMultiplicity t = 6 →
      (faceCol (dir 2 1) 4 (weight 0 (-a^2))).eval t = 0)
  rw [weight_face,eval_mul,eval_pow,eval_add,eval_pow,eval_X,eval_C]
  by_cases hz' : t = 0
  · subst t
    change (faceCol (dir 2 1) 18 P).rootMultiplicity 0 = 6 at h₀
    simp [h₀]
  have hd : (faceCol (dir 2 1) 18 P).natDegree = 18 := by
    simpa using hu.faceCol_degree ho.vertex (by decide) (by decide)
  have hg : Gaps 2 (faceCol (dir 2 1) 18 P) := faceCol_gaps (by decide) (by decide) _ _
  have hr := hg.order_bound hz'
  refine ⟨?_,fun ht => ?_⟩
  · by_contra! hgt
    have hv : 6 ∣ (faceCol (dir 2 1) 18 P).rootMultiplicity t :=
      ho.orders (by decide) (by decide) (by decide) (top_of_mem (show Bound (dir 2 1) P 18 from hu)
        ho.vertex (by simp [wt_idx])) t
    omega
  · rw [hs t hz' (ht.symm ▸ (by decide : 0 < 6)),add_neg_cancel,mul_zero]

end J2.TwoThirtyOne
