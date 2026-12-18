module

public import J2.Seven360.Double.Sites
public import J2.RationalMoment.Segment

/-! # Horizontal segments at a root of multiplicity twelve -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Double

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}


theorem next_small {p q l : ℕ}
    (g : Segment P 2 12 20 p q 2 3 l) (h : MinBad P Q)
    (hd : DegreeData P.totalDegree Q.totalDegree 120 2 3) :
    (p = 0 ∧ q = 2 ∧ l = 6) ∨
      (p = 2 ∧ q = 5 ∧ l = 5 ∧ Bound (dir (-2) 1) P 2) := by
  obtain ⟨_,_,_,_,_,hx⟩ := g.negative_data h hd (by decide)
  norm_num at hx
  have ht := g.width
  have hu := g.rise
  have hp := g.pos
  have hn : p ≤ 4 := by
    rcases hx with hx|⟨i,hi,hi',hx⟩ <;> omega
  by_cases hz : 0 < p
  · obtain ⟨u,v,hc,hs,_⟩ := g.previous h (by decide) hz
    obtain ⟨_,_,_,t⟩ := hs.segment hc h hd
    obtain ⟨_,h₁,h₂,h₃,_⟩ := t.negative_data h hd (by omega)
    have hv := t.up'
    have hlt : p ≠ 4 := by
      rintro rfl
      rw [show q = 8 by omega] at h₃
      exact absurd h₃ (by decide)
    have he : p = 2 := by omega
    have he' : q = 5 := by omega
    subst p q
    have h₀ : u = 1 := by
      by_contra hn
      have hu' : u = 2 := by omega
      have hv' : v = 4 := by omega
      rw [hu',hv'] at hc
      exact absurd hc (by decide)
    have h₄ : v = 2 := by omega
    subst u v
    right
    refine ⟨rfl,rfl,by omega,?_⟩
    have hb := hs.top.bound
    rw [show mixed (↑(1:ℕ)) (↑(2:ℕ)) = dir (-2) 1 by funext k; fin_cases k <;> simp] at hb
    exact hb
  left; omega

theorem slope_twelve {p q l u v : ℕ} (g : Segment P 2 12 20 p q u v l)
    (h : MinBad P Q) (hd : DegreeData P.totalDegree Q.totalDegree 120 2 3) :
    u = 2 ∧ v = 3 := by
  obtain ⟨_,h₁,h₂,hrest⟩ := g.negative_data h hd (by decide)
  clear hrest
  have h₀ := g.up'
  have h₃ : u*20-v*12 = 4 := by omega
  have hu : u ≤ 4 := by omega
  interval_cases u <;> omega

theorem twelve (h : Horizontal P Q T 2 3 100 20) (ht : (row T).rootMultiplicity z = 12) :
    ∃ p q l, Segment (translateX z P) 2 12 20 p q 2 3 l ∧
      Bound (dir (-3) 2) (translateX z P) 8 ∧ Bound (dir (-3) 2) (translateX z Q) 12 ∧
      ((p = 0 ∧ q = 2 ∧ l = 6) ∨
        (p = 2 ∧ q = 5 ∧ l = 5 ∧ Bound (dir (-2) 1) (translateX z P) 2)) := by
  have n := h.translate z
  have h₀ := h.bottom z
  rw [ht] at h₀
  obtain ⟨_,_,hh⟩ := Opposite.first_slope n.minimal n.data.left_pos (by decide : 0 < 12)
    (n.minimal.horizontal n.left) h₀
  obtain ⟨u,v,hc,hs⟩ := Opposite.primitive hh
  obtain ⟨p,q,l,t⟩ := hs.segment hc n.minimal n.data
  obtain ⟨rfl,rfl⟩ := slope_twelve t n.minimal n.data
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hw,_⟩ := hs.mother n.minimal n.data
  have hp := t.top.bound
  have hq := hw.bound
  rw [show mixed (↑(2:ℕ)) (↑(3:ℕ)) = dir (-3) 2 by funext k; fin_cases k <;> simp] at hp hq
  exact ⟨p,q,l,t,hp,hq,next_small t n.minimal n.data⟩

omit [CharZero K] [IsAlgClosed K] in
theorem scale_small (hp : Bound (dir (-3) 2) P 8)
    (hs : Bound (dir (-2) 1) P 2) :
    Bound (inward 1 2) (reindex (dir (-3) 2) 8 1 P) (-10) := by
  intro d hd
  obtain ⟨e,he,rfl⟩ := reindex_hit hd
  have h₀ := hp e he
  have h₁ := hs e he
  rw [wt_inward,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr h₀),wt_dir]
  rw [wt_dir] at h₁
  omega

end Double

end J2.Seven360
