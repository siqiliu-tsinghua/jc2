module

public import J2.NinetyNine.EightFourth

/-! # Excluding the eightfold branch -/

@[expose] public section
noncomputable section
namespace J2.NinetyNine
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q R S T L : Plane K} {f G : Polynomial K} {α J : K}

theorem Eight.Small.impossible (ha : α ≠ 0) (h : Eight.Small S T L (Eight.linear α ha) J G)
    (hj : J ≠ 0) : False := by
  obtain ⟨L',_,H,p,d,hl,_,hH,hp,_,hG,hb⟩ := h.relation (by intro z _; simp [linear]) (by simp [linear]) (by simp [linear]) hj
  simp only [linear,natDegree_X_sub_C] at hG hb
  exact no_fourth hl (by omega) hH hp

theorem Cluster.no_box (h : Cluster 8 P Q R f J) (hb : Box P Q) : False := by
  obtain ⟨α,ha,hp,hq,hj⟩ := Eight.reverse_data h hb
  obtain ⟨_,_,h₁,h₂⟩ := Eight.scaled_pair hp hq hj
  obtain ⟨_,_,_,_,hh⟩ := Eight.small h₁ h₂ hj
  exact Eight.Small.impossible ha hh h.jn

theorem Data.no_eight (h : Data 8 P Q R f J) : False := by
  obtain ⟨U,V,_,hU,hb⟩ := h.support
  exact hU.cluster.no_box hb

end J2.NinetyNine
