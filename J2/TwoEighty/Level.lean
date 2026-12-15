module

public import J2.Poles.TripleHeight
public import J2.Poles.ResidueCap
public import J2.Poles.SingleMoment

/-! # Reducing the exterior level at triple height and area exponent three -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial Residue

variable {K : Type*} [Field K] {P Q R : Plane K} {J z : K} {f : Polynomial K}
    {r s m n E D B γ l : ℕ} {w : Weight}

namespace Data
variable [CharZero K] [IsAlgClosed K] (h : Data r s D 3 B γ P Q R f J)
include h

theorem guide_three (hd : D.Coprime 3) (hl : D < B) (hz : 0 < f.rootMultiplicity z)
    (hu : f.rootMultiplicity z < B) (hy : 0 < w 1) (hw : w 0*D < B*w 1)
    (hp : Level w P (r*B)) : Level w Q (s*B) := by
  obtain ⟨g,o⟩ := h.outer_orders (by decide) hd hl hz hu
  have hr : 0 < r := Nat.lt_trans (by decide) h.left
  have hq : Q ≠ 0 := fun hh => (h.monic.pow s).ne_zero (by rw [← h.second,hh,map_zero])
  obtain ⟨a,ha⟩ := top_exists w hq
  have he := g hy (show w 0*↑(r*D:ℕ) < ↑(r*B:ℕ)*w 1 by
    push_cast; linear_combination (r:ℤ)*hw) (top_of_mem hp o.vertex (by simp [wt_idx])) ha
  apply ha.bound.mono
  apply le_of_eq
  apply mul_left_cancel₀ (show (↑(r*D:ℕ):ℤ) ≠ 0 from Int.natCast_ne_zero.mpr o.ep.ne')
  push_cast at he ⊢
  linear_combination he

theorem lower_three (hd : D.Coprime 3) (hl : D < B) (hv : B = 3*D)
    (hz : 0 < f.rootMultiplicity z) (hu : f.rootMultiplicity z < B)
    (hj : 1 ≤ l) (hγ : l ≤ γ) (hp : Level (dir 1 l) P (r*B)) :
    ∃ U V W, Data r s D 3 B γ U V W f J ∧ Level (dir 1 1) U (r*B) := by
  induction l,hj using Nat.le_induction generalizing P Q R with
  | base => exact ⟨_,_,_,h,by simpa using hp⟩
  | succ j hj ih =>
    have pure {U V W : Plane K} {v : Weight} (g : Data r s D 3 B γ U V W f J)
        (hx : 0 < v 0) (hy : v 0 < v 1) (hb : Level v U (r*B)) :
        ∃ a : K, PureRow v U (r*B) a := by
      have ho := (g.outer_orders (by decide) hd hl hz hu).2
      have hs : Sector U (r*B) (r*D) :=
        ⟨ho.ep,by rw [hv]; ring,ho.vertex,ho.orders⟩
      exact hs.pure (F := s*D) g.equation g.jn
        (by rw [Nat.sub_add_cancel g.bound,add_mul]) hx hy hb
    obtain ⟨a,ha⟩ := pure h (by simp) (by simp; omega) hp
    obtain ⟨hb,hf⟩ := ha.translate hp (by simp) (n := j+1) (by simp)
    have hs := h.shear (by omega) hγ a
    refine ih hs (by omega) (advance hb hf (Nat.mul_pos (by have := h.left; omega)
      (by omega)) (by simp) rfl (by simp) ?_)
    intro u t hu' ht hh
    apply pure hs _ _ hh
    · simp [blend]; omega
    simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
    have : (1:ℤ) ≤ j := by omega
    nlinarith

theorem three_level (hd : D.Coprime 3) (hb : B = 3*D) (hγ : 1 ≤ γ)
    (hz : 0 < f.rootMultiplicity z) (hu : f.rootMultiplicity z < B) :
    ∃ U V W, Data r s D 3 B 1 U V W f J := by
  have hl : D < B := by have := h.dp; omega
  obtain ⟨U,V,W,g,hp⟩ := h.lower_three hd hl hb hz hu hγ le_rfl h.table.first
  have hq := g.guide_three hd hl hz hu (by decide) (by simp; exact_mod_cast hl) hp
  obtain ⟨T,ht⟩ := Residue.table g.table.monic (Nat.mul_pos (by have := g.left; omega) (by omega))
    (by decide : 0 < 1) hp hq
  exact ⟨U,V,T,g.left,g.right,g.coprime,g.dp,g.bound,g.monic,g.degree,g.clock,
    g.first,g.second,g.jn,g.equation,ht⟩


end Data

theorem Data.triple_choice [CharZero K] [IsAlgClosed K] {c : ℕ}
    (h : Data r s D c B 1 P Q R f J) (hc : 0 < c) (hd : D.Coprime c)
    (hb : B = 3*D) (hz : 0 < f.rootMultiplicity z) (hu : f.rootMultiplicity z < B) :
    ∃ U V W, Data r s D c B 1 U V W f J ∧
      (Level (dir 3 2) U (r*B) ∨
      ∀ b : K, (faceCol (dir 1 1) (↑(r*B:ℕ)) U).rootMultiplicity b ≤ 2*(r*D) ∧
        ((faceCol (dir 1 1) (↑(r*B:ℕ)) U).rootMultiplicity b = 2*(r*D) → b = 0)) := by
  have hl : D < B := by have := h.dp; omega
  have hm : r*B = 3*(r*D) := by rw [hb]; ring
  have ho := (h.outer_orders hc hd hl hz hu).2
  have hp : Level (dir 1 1) P (r*B) := h.table.first
  have he := ho.ep
  let F := faceCol (dir 1 1) (↑(r*B:ℕ)) P
  have hF : F.natDegree = r*B := by
    simpa [F] using hp.faceCol_degree ho.vertex (by decide) (by decide)
  have hn : F ≠ 0 := by intro hz; rw [hz,natDegree_zero] at hF; omega
  by_cases hh : ∃ a : K, F.rootMultiplicity a ≥ 2*(r*D)
  · obtain ⟨a,ha⟩ := hh
    have g := h.shear (l := 1) (by decide) le_rfl a
    have hs := (g.outer_orders hc hd hl hz hu).2
    have hf := top_of_mem hp ho.vertex (by simp [wt_idx])
    have ht : Top (dir 1 1) P (↑(r*B:ℕ)) := by simpa using hf
    obtain ⟨n,hn'⟩ := ho.orders (by decide) (by decide) (by rw [dir_zero,one_mul]; omega) ht a
    change F.rootMultiplicity a = r*D*n at hn'
    have hle := order_le_degree F a
    have h₂ : 2 ≤ n := by
      rw [hn',mul_comm 2] at ha
      exact Nat.le_of_mul_le_mul_left ha he
    rcases h₂.eq_or_lt with rfl|h₂
    · have h₀ : (faceCol (dir 1 1) (↑(r*B:ℕ)) (subst (x K) (shiftY 1 a) P)).rootMultiplicity 0 =
          2*(r*D) := by
        rw [OuterOrders.diagonal_shift hp a (by rw [zero_add]; exact (lt_of_lt_of_le (show 0 < 2*(r*D) by omega) ha).ne'),zero_add]
        exact hn'.trans (mul_comm ..)
      refine ⟨_,_,_,g,.inr (fun b => ?_)⟩
      by_cases hb' : b = 0
      · exact ⟨by rw [hb',h₀],fun _ => hb'⟩
      have hh : (faceCol (dir 1 1) (↑(r*B:ℕ)) (subst (x K) (shiftY 1 a) P)).natDegree =
          r*B := by
        simpa using (show Level (dir 1 1) _ _ from g.table.first).faceCol_degree hs.vertex
          (by decide) (by decide)
      have hv := other_order (show faceCol (dir 1 1) (↑(r*B:ℕ)) (subst (x K) (shiftY 1 a) P) ≠ 0
        from by intro h₀';rw [h₀',natDegree_zero] at hh;omega) h₀ hb'
      exact ⟨by omega,fun _ => by omega⟩
    have h₃ := Nat.mul_le_mul_left (r*D) h₂
    have hh : PureRow (dir 1 1) P (r*B) a := by
      apply full_multiplicity (hf.faceCol_ne (by decide))
        (hp.faceCol_degree ho.vertex (by decide) (by decide))
      have hne : F.rootMultiplicity a = r*B := by omega
      simpa [F] using hne
    obtain ⟨hp',hf'⟩ := hh.translate hp (n := 1) (by decide) (by decide)
    exact ⟨_,_,_,g,.inl (hs.three_halves hm hp' hf')⟩
  refine ⟨_,_,_,h,.inr (fun b => ?_)⟩
  have := not_le.mp (not_exists.mp hh b)
  exact ⟨this.le,fun he => absurd he this.ne⟩

end J2.Poles
