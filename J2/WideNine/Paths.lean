module

public import J2.WideNine.Reverse
public import J2.Cluster.Unique
public import J2.PowerTrace.Split
public import J2.PowerTrace.Side
public import J2.Path.SideOrbits

/-! # The same quadratic obstruction on the zero and nonzero paths at degree 315 -/

@[expose] public section
noncomputable section
namespace J2.WideNine
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q R T U V W H : Plane K}
    {f g D : K[X]} {a b α β z J J' : K} {m n e i j : ℕ}

open Cluster Opposite
variable [CharZero K] [IsAlgClosed K]

set_option maxHeartbeats 800000 in
theorem choices : live 2 3 15 2 15 0 1 25 = [⟨1,2,5,3,1,[9,1,1,1]⟩] := by
  decide +kernel

theorem obtain_pair (h : Data 2 3 15 2 30 1 P Q R D J) (hz : D.rootMultiplicity 0 = 25) :
    ∃ α β a J f, SplitPair P Q α β a J f := by
  have g := h.at_zero hz (by decide)
  obtain ⟨T,L,t,u,s,_,ho,hm⟩ := unique_split g (by intro _ _ h _; exact h)
    (by decide +kernel) choices (by decide)
  obtain ⟨α,β,J',_,_,hf⟩ := g.split_coordinates t u s
  obtain ⟨b,hb,hb'⟩ := (masses_mem L).mp (show 9 ∈ masses L by simp [hm])
  have hn : b ≠ 0 := by
    rintro rfl
    exact ho.nz ((rootMultiplicity_pos ho.ne).mp (by rw [hb']; decide))
  obtain ⟨a,he⟩ := IsAlgClosed.exists_pow_nat_eq b (by decide : 0 < 2)
  have ha : a ≠ 0 := fun h₁ => hn (by rw [← he,h₁]; simp)
  refine ⟨α,β,a,J',_,⟨hf,ha,?_,?_,?_⟩,ho.order_zero,t.first,t.second⟩
  · rw [ho.order ha,he,hb']
  · rw [ho.order (neg_ne_zero.mpr ha),neg_sq,he,hb']
  intro x hx hx'
  by_cases h₀ : x = 0
  · rw [h₀,ho.order_zero]
  rw [ho.order h₀]
  by_contra! hlt
  have h₁ := (masses_mem L).mpr ⟨x^2,(GD.root_mem ho.ne).mpr (by omega),rfl⟩
  rw [hm] at h₁
  simp at h₁
  have hh : x^2 ≠ b := fun h₂ => (not_or.mpr ⟨hx,hx'⟩) (sq_eq_sq_iff_eq_or_eq_neg.mp (h₂.trans he.symm))
  have ht := Cover.two_orders ho.ne hh
  have hd := ho.total
  rw [hf.degree] at hd
  omega

theorem eliminate (h : Data 2 3 15 2 30 4 P Q R D J) (hz : D.rootMultiplicity 0 = 25) : False := by
  obtain ⟨_,_,_,u⟩ := h.diagonal_data (by decide) (by decide) (by decide) (by decide)
    (z := 0) (by rw [hz]; decide) (by rw [hz]; decide)
  obtain ⟨_,_,_,_,g,hs⟩ := u.double_side (by decide) (by decide) rfl (z := 0)
    (by rw [hz]; decide) (by rw [hz]; decide)
  obtain ⟨_,_,_,_,_,hp⟩ := obtain_pair g hz
  exact hp.finish g hz hs

theorem thirtieth (g : Routed P Q H z 2 3 75 30 60 25 5 2 5 3 9
    ⟨75,15,[(⟨75,30,3,1,15⟩,[5])]⟩) : False := by
  obtain ⟨_,_,hh⟩ := g.legs
  obtain ⟨T,m,L,s,ho,_⟩ := hh.head.orbits
  obtain ⟨_,_,_,_,_,_,h⟩ := s.full_coordinates (γ := 4) rfl rfl (by decide)
  exact eliminate h ho.order_zero

theorem thirtyFourth (g : Routed P Q H z 2 3 75 30 75 30 3 1 15 2 25 ⟨75,15,[]⟩) : False := by
  obtain ⟨U,V,R,f,J,h,hz,_⟩ := Poles.input g.toBranch (γ := 4) rfl rfl
  apply eliminate (h.translate (z^3))
  rw [order_comp h.monic.ne_zero (by rw [map_add,derivative_C]; simp),eval_add,eval_X,eval_C,zero_add,hz]

end J2.WideNine
