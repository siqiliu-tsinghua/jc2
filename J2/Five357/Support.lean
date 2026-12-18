module

public import J2.Five357.Input
public import J2.TwoTen.Ten.Transform

/-! # Exterior centres of the full column at double height -/

@[expose] public section
noncomputable section
namespace J2.Five357
open Polynomial Poles Residue TwoTen.Ten

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {β J : K} {l : ℕ} {w : Weight}

namespace Input
variable (h : Input P Q R β J)
include h

theorem guide : Guides P 21 Q 51 51 ∧ OuterOrders P 42 21 :=
  h.data.outer_orders (by decide) (by decide) (by decide) (z := 0)
    (by rw [order h.nz]; decide) (by rw [order h.nz]; decide)

theorem before (hx : 0 < w 0) (hy : w 0 < w 1) (hp : Level w P 42) :
    ∃ a : K, PureRow w P 42 a :=
  h.guide.2.pure_two (by decide) (by decide) h.data.equation h.data.jn rfl hx hy hp

theorem partner (hl : 0 < l) (hu : l ≤ 2) (hp : Level (dir l 1) P 42) :
    Level (dir l 1) Q 102 := by
  have hn : Q ≠ 0 := fun he =>
    (h.data.monic.pow 17).ne_zero (by rw [← h.data.second,he,map_zero])
  exact h.guide.1.double (by decide) h.guide.2.vertex hn hl hu hp

theorem diagonal (hl : 1 ≤ l) (hu : l ≤ 4) (hp : Level (dir 1 l) P 42) :
    ∃ U V W, Input U V W β J ∧ Level (dir 1 1) U 42 := by
  induction l,hl using Nat.le_induction generalizing P Q R with
  | base => exact ⟨_,_,_,h,by simpa using hp⟩
  | succ k hk ih =>
    obtain ⟨a,ha⟩ := h.before (by simp) (by simp; omega) hp
    obtain ⟨hb,hf⟩ := ha.translate hp (by simp) (n := k+1) (by simp)
    have hs := h.shift (by omega) hu a
    refine ih hs (by omega) (advance hb hf (by decide) (by simp) rfl (by simp) ?_)
    intro u t hu' ht he
    apply hs.before _ _ he
    · simp [blend]; omega
    simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
    have hk' : (1:ℤ) ≤ k := by omega
    nlinarith

theorem sides (hp : Level (dir 1 1) P 42)
    (ho : (faceCol (dir 1 1) (↑(42:ℕ)) P).rootMultiplicity 0 = 21) :
    Bound (axis 0) P 21 ∧ Bound (axis 0) Q 51 := by
  obtain ⟨hg,g⟩ := h.guide
  have hb := g.cap_one rfl hp ho
  exact ⟨hb,hg.right (by decide) (by decide) g.vertex (by decide) hb h.data.table.monic.bound⟩

theorem inner : Bound (inward 1 2) P (-35) ∧ Bound (inward 1 2) Q (-85) := by
  have ht := h.terminal
  exact ⟨weaken ht.first (by decide) (by decide),weaken ht.second (by decide) (by decide)⟩

theorem support :
    ∃ U V W δ, Input U V W β J ∧ Box U 21 7 δ ∧ Box V 51 17 δ := by
  obtain ⟨U,V,W,g,hp⟩ := h.diagonal (l := 4) (by decide) le_rfl h.data.table.first
  obtain ⟨a,ha|ha⟩ := g.guide.2.choose_root rfl hp
  · have hv := g.guide.2.vertex
    have ht := top_of_mem hp hv (by simp [wt_idx])
    have ht' : PureRow (dir 1 1) U 42 a := full_multiplicity (ht.faceCol_ne (by decide))
      (hp.faceCol_degree hv (by decide) (by decide)) (by simpa using ha)
    obtain ⟨hb,hm⟩ := ht'.translate hp (n := 1) (by decide) (by decide)
    have f := g.shift (n := 1) (by decide) (by decide) a
    have h₁ := f.guide.2.half rfl hb hm
    have h₂ := f.partner (l := 2) (by decide) le_rfl h₁
    exact ⟨_,_,_,0,f,half_box h₁ f.inner.1,half_box h₂ f.inner.2⟩
  have f := g.shift (n := 1) (by decide) (by decide) a
  have hb : Level (dir 1 1) (move a U) 42 := moved hp a
  have hd : (faceCol (dir 1 1) (↑(42:ℕ)) (move a U)).rootMultiplicity 0 = 21 := by
    rw [move,OuterOrders.diagonal_shift hp a (by rw [zero_add,ha]; omega),zero_add,ha]
  obtain ⟨δ,hδ,hδ'⟩ := f.guide.2.other_root rfl hb hd
  change (faceCol (dir 1 1) (↑(42:ℕ)) (move a U)).rootMultiplicity δ = 21 at hδ'
  have l := f.shift (n := 1) (by decide) (by decide) δ
  have hi : Level (dir 1 1) (move δ (move a U)) 42 := moved hb δ
  have hi' : (faceCol (dir 1 1) (↑(42:ℕ)) (move δ (move a U))).rootMultiplicity 0 = 21 := by
    rw [move,OuterOrders.diagonal_shift hb δ (by rw [zero_add,hδ']; omega),zero_add,hδ']
  obtain ⟨h₁,h₂⟩ := f.sides hb hd
  obtain ⟨h₃,h₄⟩ := l.sides hi hi'
  exact ⟨_,_,_,δ,f,⟨hb,h₁,h₃,fun he => (hδ he).elim,f.inner.1⟩,
    ⟨f.partner (l := 1) (by decide) (by decide) hb,h₂,h₄,fun he => (hδ he).elim,f.inner.2⟩⟩

end Input

end J2.Five357
