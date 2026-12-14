module

public import J2.Poles.TripleFourFace
public import J2.Poles.ClockTwo

/-! # Lowering the exterior level with an area exponent of four -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial Residue

variable {K : Type*} [Field K] {P Q R : Plane K} {J z : K} {f : Polynomial K}
    {r s m n E D B γ l : ℕ} {w : Weight}

def TripleFourSide (P : Plane K) (m E : ℕ) : Prop :=
  Level (dir 3 1) P m ∨
  (Level (dir 2 1) P m ∧ ∃ c : K, ∀ z : K,
    (faceCol (dir 2 1) m P).rootMultiplicity z ≤ E ∧
    ((faceCol (dir 2 1) m P).rootMultiplicity z = E → z = 0 ∨ z^2 = c)) ∨
  ∃ b : K, b ≠ 0 ∧ (faceCol (dir 1 1) m P).rootMultiplicity 0 = 2*E ∧
    (faceCol (dir 1 1) m P).rootMultiplicity b = E ∧
    Bound (inward 1 1) (center 0 (invert 1 m P)) (-(↑(2*E:ℕ):ℤ)) ∧
    Bound (inward 1 1) (center b (invert 1 m P)) (-(E:ℤ))

theorem inward_of_cap {k : ℕ} (h : Bound (axis 0) P (k:ℤ)) (he : k+n = m) :
    Bound (inward 1 1) (invert 1 m P) (-(n:ℤ)) := by
  intro d hd
  obtain ⟨u,hu,rfl⟩ := reindex_hit hd
  have hh := h _ hu
  rw [wt_axis] at hh
  rw [wt_inward,idx_left,idx_right,wt_dir,Nat.cast_one,mul_one,mul_one,mul_one]
  omega

namespace Data
variable [CharZero K] [IsAlgClosed K] (h : Data r s D 4 B γ P Q R f J)
include h

theorem guide_four (hd : D.Coprime 4) (hl : D < B) (hz : 0 < f.rootMultiplicity z)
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

theorem lower_four (hd : D.Coprime 4) (hl : D < B) (hv : B = 2*D ∨ B = 3*D)
    (hz : 0 < f.rootMultiplicity z) (hu : f.rootMultiplicity z < B)
    (hj : 1 ≤ l) (hγ : l ≤ γ) (hp : Level (dir 1 l) P (r*B)) :
    ∃ U V W, Data r s D 4 B γ U V W f J ∧ Level (dir 1 1) U (r*B) := by
  induction l,hj using Nat.le_induction generalizing P Q R with
  | base => exact ⟨_,_,_,h,by simpa using hp⟩
  | succ j hj ih =>
    have pure {U V W : Plane K} {v : Weight} (g : Data r s D 4 B γ U V W f J)
        (hx : 0 < v 0) (hy : v 0 < v 1) (hb : Level v U (r*B)) :
        ∃ a : K, PureRow v U (r*B) a := by
      have ho := (g.outer_orders (by decide) hd hl hz hu).2
      rcases hv with hv|hv
      · exact ho.pure_four (by rw [hv]; ring) g.equation g.jn
          (by rw [Nat.sub_add_cancel g.bound,add_mul]) hx hy hb
      by_contra hh
      rcases ho.triple_four (by rw [hv]; ring) g.equation g.jn
        (by rw [Nat.sub_add_cancel g.bound,add_mul]) hx (hx.trans hy)
        (by omega) hb hh with ⟨he,_⟩|he <;> omega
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

theorem four_level (hd : D.Coprime 4) (hb : B = 2*D ∨ B = 3*D) (hγ : 1 ≤ γ)
    (hz : 0 < f.rootMultiplicity z) (hu : f.rootMultiplicity z < B) :
    ∃ U V W, Data r s D 4 B 1 U V W f J := by
  have hl : D < B := by have := h.dp; omega
  obtain ⟨U,V,W,g,hp⟩ := h.lower_four hd hl hb hz hu hγ le_rfl h.table.first
  have hq := g.guide_four hd hl hz hu (by decide) (by simp; exact_mod_cast hl) hp
  obtain ⟨T,ht⟩ := Residue.table g.table.monic (Nat.mul_pos (by have := g.left; omega) (by omega))
    (by decide : 0 < 1) hp hq
  exact ⟨U,V,T,g.left,g.right,g.coprime,g.dp,g.bound,g.monic,g.degree,g.clock,
    g.first,g.second,g.jn,g.equation,ht⟩

end Data

theorem Data.triple_four_side [CharZero K] [IsAlgClosed K]
    (h : Data r s D 4 B 1 P Q R f J) (hd : D.Coprime 4) (hb : B = 3*D)
    (hz : 0 < f.rootMultiplicity z) (hu : f.rootMultiplicity z < B) :
    ∃ U V W, Data r s D 4 B 1 U V W f J ∧ TripleFourSide U (r*B) (r*D) := by
  have hl : D < B := by have := h.dp; omega
  have hm : r*B = 3*(r*D) := by rw [hb]; ring
  have ho := (h.outer_orders (by decide) hd hl hz hu).2
  have hp : Level (dir 1 1) P (r*B) := h.table.first
  by_cases hh : ∃ a : K, PureRow (dir 1 1) P (r*B) a
  · obtain ⟨a,ha⟩ := hh
    have g := h.shear (l := 1) (by decide) le_rfl a
    have hs := (g.outer_orders (by decide) hd hl hz hu).2
    obtain ⟨hp',hf⟩ := ha.translate hp (n := 1) (by decide) (by decide)
    have hi : (r+s)*D-4+4 = r*D+s*D := by rw [Nat.sub_add_cancel g.bound,add_mul]
    have hl' : Level (dir 2 1) _ (r*B) :=
      hs.triple_jump hm g.equation g.jn hi (p := 1) (by decide) (by decide) hp' hf
    refine ⟨_,_,_,g,?_⟩
    rcases hs.endpoint (k := 2) le_rfl (by omega) hl' with he|he
    · have hu' := zero_mono hl' hs.vertex (by decide) (by decide) (by simpa using he)
      exact .inl (hs.triple_jump hm g.equation g.jn hi (p := 2)
        (by decide) (by decide) hl' hu')
    exact .inr (.inl ⟨hl',hs.half_pair hm hl' he⟩)
  obtain ⟨_,a,ha⟩ := (ho.triple_four hm h.equation h.jn
    (by rw [Nat.sub_add_cancel h.bound,add_mul]) (by decide) (by decide) (by decide) hp hh
    ).resolve_right (by decide)
  rw [dir_one,mul_one] at ha
  have g := h.shear (l := 1) (by decide) le_rfl a
  have hs := (g.outer_orders (by decide) hd hl hz hu).2
  have h₀ : (faceCol (dir 1 1) (↑(r*B:ℕ)) (subst (x K) (shiftY 1 a) P)).rootMultiplicity 0 =
      2*(r*D) := by
    have := ho.ep
    rw [OuterOrders.diagonal_shift hp a (by rw [zero_add,ha]; omega),zero_add,ha]
  obtain ⟨b,hb',h₁⟩ := hs.small_root hm g.table.first h₀
  refine ⟨_,_,_,g,.inr (.inr ⟨b,hb',h₀,h₁,?_,?_⟩)⟩
  · rw [center,map_zero,add_zero,subst_id]
    exact inward_of_cap (hs.cap_large_four hm g.table.first h₀ g.equation g.jn
      (by rw [Nat.sub_add_cancel g.bound,add_mul])) (by omega)
  have t := g.shear (l := 1) (by decide) le_rfl b
  have ht := (t.outer_orders (by decide) hd hl hz hu).2
  unfold invert
  rw [← reindex_shear (l := 1) (by decide)]
  apply inward_of_cap (ht.cap_small hm t.table.first ?_) (by omega)
  have := hs.ep
  rw [OuterOrders.diagonal_shift (show Level (dir 1 1) _ _ from g.table.first) b
    (by rw [zero_add,h₁]; omega),zero_add,h₁]

end J2.Poles
