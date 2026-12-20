module

public import J2.Five400.Split
public import J2.Poles.Return

/-! # The common index and both grids survive descent to the diagonal -/

@[expose] public section
noncomputable section
namespace J2.Five400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD
open scoped Classical

variable {w t e x₁ x₂ r s : K}

variable [CharZero K] [IsAlgClosed K]

open CommonRow

structure Aligned (P Q : Plane K) (f : K[X]) : Prop where
  common : Index 3 4 20 127 P Q f 125
  gp : Grid P 3 4 60
  gq : Grid Q 3 4 80

omit [IsAlgClosed K] in
theorem Aligned.move (h : Aligned P Q f) (hi : 0 < i)
    (hr : PureRow (dir 1 i) P 60 z) :
    Aligned (subst (x K) (shiftY i z) P) (subst (x K) (shiftY i z) Q) f := by
  by_cases hz : z = 0
  · simpa [hz,shiftY] using h
  have hg := IntegralAxis.aligned_mod (q := 3) h.gp hr hz (by decide) (by decide)
  refine ⟨⟨h.common.pos,h.common.bound,h.common.primitive,?_⟩,h.gp.shift hg z,h.gq.shift hg z⟩
  obtain ⟨F,g,he,ht,hl⟩ := h.common.witness
  obtain ⟨W,hw,hh⟩ := ht.eq
  refine ⟨F,g,he,⟨ht.ne,subst (x K) (shiftY i z) W,?_,(border_shear _ hi z).trans hh⟩,hl⟩
  rw [he.move,hw,map_mul,map_pow,subst_x]

theorem descend (h : Upper 60 80 1 13 P Q (f^3) (f^4) J)
    (hs : Aligned P Q f) (hl : 1 ≤ i) (hp : Level (dir 1 i) P 60) :
    ∃ U V, Upper 60 80 1 13 U V (f^3) (f^4) J ∧ Aligned U V f ∧
      Level (dir 1 1) U 60 ∧ Level (dir 1 1) V 80 := by
  induction i,hl using Nat.le_induction generalizing P Q with
  | base =>
    exact ⟨_,_,h,hs,hp,h.outer.1.bound_at h.mp h.lp h.vertex
      (fun hz => h.gn (by rw [← h.second,hz,map_zero])) hp⟩
  | succ k hk ih =>
    obtain ⟨z,hz⟩ := h.pure (by simp) (by rw [dir_zero,dir_one]; omega) hp
    obtain ⟨hb,hm⟩ := hz.translate hp (by simp) (n := k+1) (by simp)
    have hh := h.shift (by omega : 0 < k+1) z
    refine ih hh (hs.move (by omega) hz) (advance hb hm h.mp (by simp) rfl (by simp) ?_)
    intro u t h₁ h₂ h₃
    apply hh.pure _ _ h₃
    · simp [blend]; omega
    · simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
      have hle : (1:ℤ) ≤ k := by omega
      nlinarith

set_option maxHeartbeats 540000 in
theorem reduce (h : Data 3 4 20 13 20 21 P Q R f J) (hs : Aligned P Q f)
    (hz : f.rootMultiplicity 0 = 4) :
    ∃ U V S, Data 3 4 20 13 20 1 U V S f J ∧ Aligned U V f := by
  have hu := IntegralAxis.upper h.toFace (by decide) (by omega) (by omega) (by decide)
  obtain ⟨U,V,g,hw,hp,hq⟩ := descend hu hs (by decide : 1 ≤ 21) h.table.first
  have hU : MonicY U 60 :=
    ⟨hp.axis_of_level (by decide),Double.monic_slice (n := 3) (m := 20) hp g.first h.monic h.degree⟩
  obtain ⟨S,hS⟩ := Residue.table hU (by decide) (by decide : 0 < 1) hp (n := 80) hq
  exact ⟨_,_,_,⟨h.left,h.right,h.coprime,h.dp,h.bound,h.monic,h.degree,h.clock,g.first,g.second,
    h.jn,by simpa using g.equation,hS⟩,hw⟩

end J2.Five400
