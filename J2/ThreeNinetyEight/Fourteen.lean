module

public import J2.ThreeNinetyEight.Table
import J2.Path.SideSeries
import J2.Eightfold.Mark
import J2.CommonRow.Ramified
import J2.Residue.ScaleZero
import J2.Residue.Passage

/-! # The octuple residue at depth five through the two preceding faces -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

open Cluster

private theorem atMiddle
    (s : PositiveSide P Q U 2 3 132 60 18 33 12 9 2 3 42 7)
    (t : PositiveSide P Q V 2 3 132 108 24 60 18 8 1 6 84 7)
    (hc : Centered P Q 2 3 108 24 108) {α β : K} (ha : α ≠ 0) (hb : β ≠ 0) :
    AtIndex (MvPolynomial.C α*reindex (mixed ↑(9:ℕ) ↑(2:ℕ)) ↑(2*42:ℕ) 1 P) (MvPolynomial.C β*reindex (mixed ↑(9:ℕ) ↑(2:ℕ)) ↑(3*42:ℕ) 1 Q)
      36 512 45 0 := by
  obtain ⟨T,hT⟩ := hc.toNormal.horizontal_data
  have hp := hT.minimal.horizontal hT.left
  have hQ := hT.minimal.horizontal_right hT.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (by decide) hQ.bound
  have hm := pow_ne_zero n hT.top_orders.1
  obtain ⟨x,hx⟩ := only_denominator hT (hT.only_center hc (by decide)) hr hm
  obtain ⟨S,W,hW,h0,_,hsrc,hh⟩ := t.expansion hp hr ha hb (e := 92) rfl (N := 1024) (by decide)
  have h₁ := t.select ha hb rfl rfl hW h0 hsrc (by decide) (by decide) (i := 89) le_rfl
    (by decide) (by decide) (SideVanish.light (by decide))
  have hz : entry W 89 (2*24-1) = 0 := by
    rw [← slice_coeff]
    apply hh.vanish (mul_ne_zero hm hT.top_orders.1) hx (by decide) (by decide) (w := 4) _
      (by decide)
    exact fun hn => hT.infinity hr hm hn (by decide) (by decide)
  rw [hz] at h₁
  have h₂ := t.first.bound
  have h₃ := t.second.bound
  rw [Nat.cast_one] at h₂ h₃ h₁
  obtain ⟨h₄,h₅⟩ := h₂.parent_gap α (m := 36) s.first.bound (d := 7) rfl rfl
  obtain ⟨h₆,h₇⟩ := h₃.parent_gap β (m := 54) s.second.bound (d := 7) rfl rfl
  have hh' := h₁.next (by decide) (by decide) (by decide) h₄ h₆ (j := 45) rfl
    (M := 512) (by decide)
  rw [h₅,h₇] at hh'
  exact hh'

theorem track14 (g : Routed P Q H z 2 3 108 24 33 12 3 1 3 2 8
    ⟨108,12,[(⟨60,18,9,2,6⟩,[3]),(⟨108,24,8,1,12⟩,[6])]⟩) : False := by
  obtain ⟨_,_,hg⟩ := g.legs
  cases hg
  rename_i leg rest
  obtain ⟨U,l,s⟩ := leg.realize
  obtain ⟨V,m,t⟩ := rest.head.realize
  have h₁ : 18 = 12+2*l := s.rise
  have h₂ : 24 = 18+1*m := t.rise
  obtain rfl : l = 3 := by omega
  obtain rfl : m = 6 := by omega
  change PositiveSide P Q U 2 3 132 60 18 33 12 9 2 3 42 7 at s
  change PositiveSide P Q V 2 3 132 108 24 60 18 8 1 6 84 7 at t
  obtain ⟨α,β,J,ha,hb,hs⟩ := s.coordinates
  obtain ⟨B,W,hW,he⟩ := atMiddle s t g.centered ha hb
  have hm := (GD.unit_order s.col_ne 0).trans s.col_zero
  have h₀ : (border B).rootMultiplicity 0 = 2*12 := by
    have hn := pow_ne_zero 2 hs.monic.ne_zero
    rw [hW.full_order (by decide) (hs.first.trans_ne hn)
      (by rw [hs.first,natDegree_pow,hs.degree]),hs.first,order_pow hs.monic.ne_zero,hm]
  have hv := s.select ha hb rfl rfl hW h₀ hs.source (by decide) (by decide) (i := 45)
    le_rfl (by decide) (by decide) (SideVanish.light (by decide))
  rw [he] at hv
  obtain ⟨a,b,L,ha',hb',hf⟩ := Cover.face_coordinates g.toBranch
  obtain ⟨hp,hp'⟩ := CommonRow.gap s.first.bound g.leading_left.bound (a := 3) (B := 12) rfl rfl α
  obtain ⟨hq,hq'⟩ := CommonRow.gap s.second.bound g.leading_right.bound (a := 3) (B := 12) rfl rfl β
  have hh := hv.next (by decide) (by decide) (by decide) hp hq (j := 6) rfl (M := 60) (by decide)
  change AtIndex (K := K) (focus 3 1 (2*12) _) (focus 3 1 (3*12) _) 24 60 6 0 at hh
  rw [hp',hq'] at hh
  have ht := hh.scale_zero (div_ne_zero ha' ha) (b/β)
  rw [map_mul,ramify_C,map_mul,ramify_C,← mul_assoc,← mul_assoc,← map_mul,
    ← map_mul,div_mul_cancel₀ _ ha,div_mul_cancel₀ _ hb] at ht
  have hmark := Eightfold.mark g.toBranch (by decide) (by decide) (by decide +kernel)
  apply Eightfold.ramified_third hf hmark (v := 0) (by decide : 0 < 2) _ rfl
  rw [map_mul,ramify_C,map_mul,ramify_C]
  exact ht

end J2.ThreeNinetyEight
