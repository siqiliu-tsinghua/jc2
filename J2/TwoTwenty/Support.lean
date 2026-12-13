module

public import J2.TwoTwenty.Input
public import J2.TwoTen.Ten.Transform
public import J2.Poles.DoubleBox

/-! # The common support bounds before the ninth-order change of variables -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Polynomial Poles Residue TwoTen.Ten

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q R : Plane K} {z J : K} {r s l : ℕ} {w : Weight}

theorem guide (g : Input r s P Q R z J) (hz : z ≠ 0) :
    Guides P (↑(r*5:ℕ)) Q (↑(s*5:ℕ)) (↑(s*5:ℕ)) ∧ OuterOrders P (r*10) (r*5) :=
  g.outer_orders (by decide) (by decide) (by decide) (z := 0)
    (by rw [order hz]; decide) (by rw [order hz]; decide)

theorem before (g : Input r s P Q R z J) (hz : z ≠ 0) (hx : 0 < w 0)
    (hy : w 0 < w 1) (hp : Level w P (r*10)) : ∃ a : K, PureRow w P (r*10) a :=
  (guide g hz).2.pure_four (by omega) g.equation g.jn
    (by rw [Nat.sub_add_cancel g.bound,add_mul]) hx hy hp

theorem partner (g : Input r s P Q R z J) (hz : z ≠ 0) (hl : 0 < l) (hu : l ≤ 2)
    (hp : Level (dir l 1) P (r*10)) : Level (dir l 1) Q (s*10) := by
  obtain ⟨hg,ho⟩ := guide g hz
  have he := ho.ep
  have hv := ho.vertex
  have hn : Q ≠ 0 := fun h => (g.monic.pow s).ne_zero (by rw [← g.second,h,map_zero])
  rw [show r*10 = 2*(r*5) by omega] at hp hv
  rw [show s*10 = 2*(s*5) by omega]
  exact hg.double he hv hn hl hu hp

theorem diagonal (g : Input r s P Q R z J) (hz : z ≠ 0)
    (hl : 1 ≤ l) (hu : l ≤ 6) (hp : Level (dir 1 l) P (r*10)) :
    ∃ U V W, Input r s U V W z J ∧ Level (dir 1 1) U (r*10) := by
  induction l,hl using Nat.le_induction generalizing P Q R with
  | base => exact ⟨_,_,_,g,by simpa using hp⟩
  | succ k hk ih =>
    obtain ⟨a,ha⟩ := before g hz (by simp) (by rw [dir_zero,dir_one]; omega) hp
    obtain ⟨hb,hf⟩ := ha.translate hp (by simp) (n := k+1) (by simp)
    have hs := g.shear (by omega) hu a
    refine ih hs (by omega) (advance hb hf (by have := g.left; omega) (by simp) rfl (by simp) ?_)
    intro u t hu' ht h
    apply before hs hz _ _ h
    · simp [blend]; omega
    · simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
      have hk' : (1:ℤ) ≤ k := by omega
      nlinarith

theorem sides (g : Input r s P Q R z J) (hz : z ≠ 0)
    (hp : Level (dir 1 1) P (r*10)) (ho : (faceCol (dir 1 1) (↑(r*10:ℕ)) P).rootMultiplicity 0 = r*5) :
    Bound (axis 0) P (↑(r*5:ℕ)) ∧ Bound (axis 0) Q (↑(s*5:ℕ)) := by
  obtain ⟨hg,h⟩ := guide g hz
  have hb := h.cap_one (by omega) hp ho
  have := g.left
  have := g.right
  exact ⟨hb,hg.right (by omega) (by omega) h.vertex (by omega) hb g.table.monic.bound⟩

theorem support (g : Input r s P Q R z J) (hz : z ≠ 0) (hrs : r+s = 7) :
    ∃ U V W δ, Input r s U V W z J ∧ Box U (r*5) r δ ∧ Box V (s*5) s δ := by
  obtain ⟨U,V,W,h,hp⟩ := diagonal g hz (l := 6) (by decide) le_rfl g.table.first
  have he : r*10 = 2*(r*5) := by omega
  have he' : s*10 = 2*(s*5) := by omega
  have hr := g.left
  obtain ⟨a,ha|ha⟩ := (guide h hz).2.choose_root he hp
  · have hv := (guide h hz).2.vertex
    have ht := top_of_mem hp hv (by simp [wt_idx])
    have ht' : PureRow (dir 1 1) U (r*10) a := full_multiplicity (ht.faceCol_ne (by decide))
      (hp.faceCol_degree hv (by decide) (by decide)) (by simpa using ha)
    obtain ⟨hb,hm⟩ := ht'.translate hp (n := 1) (by decide) (by decide)
    have f := h.shear (l := 1) (by decide) (by decide) a
    have t := terminal f hz hrs
    have h₁ := (guide f hz).2.half he hb hm
    have h₂ := partner f hz (l := 2) (by decide) le_rfl (by simpa using h₁)
    refine ⟨_,_,_,0,f,half_box ?_ ?_,half_box ?_ ?_⟩
    · simpa [Level,he] using h₁
    · rw [show 2*(r*5)-r = r*9 by omega]
      simpa using t.first
    · simpa [Level,he'] using h₂
    · rw [show 2*(s*5)-s = s*9 by omega]
      simpa using t.second
  have f := h.shear (l := 1) (by decide) (by decide) a
  have hb : Level (dir 1 1) (move a U) (r*10) := moved hp a
  have hd : (faceCol (dir 1 1) (↑(r*10:ℕ)) (move a U)).rootMultiplicity 0 = r*5 := by
    rw [move,OuterOrders.diagonal_shift hp a (by rw [zero_add,ha]; omega),zero_add,ha]
  obtain ⟨δ,hδ,hδ'⟩ := (guide f hz).2.other_root he hb hd
  change (faceCol (dir 1 1) (↑(r*10:ℕ)) (move a U)).rootMultiplicity δ = r*5 at hδ'
  have l := f.shear (l := 1) (by decide) (by decide) δ
  have hi : Level (dir 1 1) (move δ (move a U)) (r*10) := moved hb δ
  have hi' : (faceCol (dir 1 1) (↑(r*10:ℕ)) (move δ (move a U))).rootMultiplicity 0 = r*5 := by
    rw [move,OuterOrders.diagonal_shift hb δ (by rw [zero_add,hδ']; omega),zero_add,hδ']
  obtain ⟨h₁,h₂⟩ := sides f hz hb hd
  obtain ⟨h₃,h₄⟩ := sides l hz hi hi'
  have t := terminal f hz hrs
  refine ⟨_,_,_,δ,f,⟨?_,h₁,h₃,fun he => (hδ he).elim,?_⟩,⟨?_,h₂,h₄,fun he => (hδ he).elim,?_⟩⟩
  · simpa [Level,he] using hb
  · rw [show 2*(r*5)-r = r*9 by omega]
    simpa using t.first
  · simpa [Level,he'] using partner f hz (l := 1) (by decide) (by decide) (by simpa using hb)
  · rw [show 2*(s*5)-s = s*9 by omega]
    simpa using t.second

end J2.TwoTwenty
