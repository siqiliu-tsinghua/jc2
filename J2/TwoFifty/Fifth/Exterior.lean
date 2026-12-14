module

public import J2.TwoFifty.Fifth.Frame

/-! # At clock four the only possible split has exterior slope two -/

@[expose] public section
noncomputable section
namespace J2.TwoFifty.Fifth
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}
    {J z : K} {n : ℕ} {w : Weight}

private theorem integral {a b : ℤ} (ha : 0 < a) (hb : a < b) (hu : b < 4*a)
    (hd : 50*b-a*50 ∣ (a*4-b)*25) (he : a ∣ 2*b) : b = 2*a := by
  have h := Int.le_of_dvd (show 0 < (a*4-b)*25 by omega) hd
  obtain ⟨k,hk⟩ := he
  have hlo : 2 < k := lt_of_mul_lt_mul_left (by omega) ha.le
  have hhi : k ≤ 4 := le_of_mul_le_mul_left (by omega) ha
  rcases (show k = 3 ∨ k = 4 by omega) with rfl|rfl
  · obtain ⟨l,hl⟩ := hd
    have : 2 < l := lt_of_mul_lt_mul_left (by omega) (show 0 ≤ 50*b-a*50 by omega)
    have : l < 3 := lt_of_mul_lt_mul_left (by omega) (show 0 ≤ 50*b-a*50 by omega)
    omega
  · omega

namespace Pair
variable (h : Pair P Q z J)
include h

theorem half (hx : 0 < w 0) (hy : w 0 < w 1) (hp : Level w Q 50)
    (hh : ¬∃ z, PureRow w Q 50 z) (b : K) (hb : 0 < (faceCol w (50*w 1) Q).rootMultiplicity b) :
    (faceCol w (50*w 1) Q).rootMultiplicity b = 25 := by
  have ht := top_of_mem hp h.vertex (by simp [wt_idx])
  have hf := ht.faceCol_ne hx.ne'
  have hd := hp.faceCol_degree h.vertex hx (hx.trans hy)
  have hlt := lt_of_le_of_ne ((order_le_degree _ b).trans_eq hd)
    (fun hz => hh ⟨b,full_multiplicity hf hd hz⟩)
  have := h.order (hx.trans hy) hx.ne' (by omega) ht b
  norm_num at this hlt
  omega

theorem pure (hx : 0 < w 0) (hy : w 0 < w 1) (hne : w 1 ≠ 2*w 0)
    (hp : Level w Q 50) : ∃ b, PureRow w Q 50 b := by
  have ht := top_of_mem hp h.vertex (by simp [wt_idx])
  have hf := ht.faceCol_ne hx.ne'
  have hd := hp.faceCol_degree h.vertex hx (hx.trans hy)
  by_contra hh
  obtain ⟨hu,b,hb,hdiv⟩ := outer_pole (E := 50) (F := 20) (c := 4) h.swapped
    (neg_ne_zero.mpr h.jn) rfl h.vertex (by decide) (by decide) hx (hx.trans hy)
    (by norm_num; omega) hp hh
  norm_num at hdiv hu
  rw [h.half hx hy hp hh b hb] at hdiv
  have hg : Gaps 3 (faceCol w (50*w 1) Q) :=
    no_half_gap (fun he => hne (integral hx hy (by omega) hdiv he))
  have hl := lt_of_le_of_ne ((order_le_degree _ (0:K)).trans_eq hd)
    (fun hz => hh ⟨0,full_multiplicity hf hd hz⟩)
  norm_num at hl hd
  obtain ⟨t,_,hp',ht'⟩ := hg.order_at_zero hf (by omega)
  rw [h.half hx hy hp hh t hp',hd] at ht'
  omega

theorem left₂ (hp : Level (dir 1 2) Q 50) : Level (dir 1 2) P 20 := by
  obtain ⟨A,hA⟩ := top_exists (dir 1 2) h.pn
  have hc := h.outer.1 (by simp : 0 < dir 1 2 1) (by decide)
    (top_of_mem hp h.vertex (by simp [wt_idx])) hA
  exact hA.bound.mono (by norm_num at hc ⊢; omega)

theorem left₁ (hp : Level (dir 1 1) Q 50) : Level (dir 1 1) P 20 :=
  h.outer.1.bound_at (m := 50) (l := 1) (n := 20) (by decide) (by decide) h.vertex h.pn hp

end Pair

theorem Frame.descend (h : Frame P Q z J) (hn : 2 ≤ n) (hp : Level (dir 1 n) Q 50) :
    ∃ U V, Frame U V z J ∧ Level (dir 1 2) V 50 := by
  induction n,hn using Nat.le_induction generalizing P Q with
  | base => exact ⟨P,Q,h,hp⟩
  | succ n hn ih =>
    obtain ⟨b,hb⟩ := h.toPair.pure (by simp) (by simp; omega) (by simp; omega) hp
    obtain ⟨ht,hm⟩ := hb.translate hp (by simp) (n := n+1) (by simp)
    have h' := h.shift (by omega : 2 ≤ n+1) b
    refine ih h' (advance ht hm (by decide) (by simp) rfl (by simp) ?_)
    intro u t hu hv hw
    apply h'.toPair.pure _ _ _ hw
    all_goals simp [blend]; nlinarith

theorem Frame.cases (h : Frame P Q z J) (hp : Level (dir 1 2) Q 50) :
    (∃ U V, Frame U V z J ∧ Level (dir 1 1) V 50) ∨ ¬∃ b, PureRow (dir 1 2) Q 50 b := by
  by_cases hh : ∃ b, PureRow (dir 1 2) Q 50 b
  · obtain ⟨b,hb⟩ := hh
    obtain ⟨ht,hm⟩ := hb.translate hp (by simp) (n := 2) (by simp)
    have h' := h.shift (by decide : 2 ≤ 2) b
    refine Or.inl ⟨_,_,h',advance ht hm (by decide) (by simp) rfl (by decide) ?_⟩
    intro u t hu hv hw
    apply h'.toPair.pure _ _ _ hw
    all_goals simp [blend]; omega
  exact Or.inr hh

end J2.TwoFifty.Fifth
