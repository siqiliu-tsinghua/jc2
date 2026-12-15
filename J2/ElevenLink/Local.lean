module

public import J2.TwoTwentyEight.First
public import J2.Residue.RamifiedGap
public import J2.Path.SingleOrbit

/-! # The third residue of an elevenfold root at arbitrary height -/

@[expose] public section
noncomputable section
namespace J2.ElevenLink
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H T R L : Plane K} {f g : Polynomial K} {z J w : K}
    {M B v u c i j l m n : ℕ}

/-- On a crossing of height B the remaining roots are all simple. -/
structure Mark (B : ℕ) (f : Polynomial K) (z : K) : Prop where
  size : 11 < B
  root : f.rootMultiplicity z = 11
  simple : ∀ t : K, t ≠ z → f.rootMultiplicity t ≤ 1

variable (h : Face 3 4 3 2 B P Q f J) (s : Mark B f z)
include h s

theorem small : Tie (center z P) (center z Q) 3 4 11 1 4 := by
  have hc := h.chart s.root (by decide)
  obtain ⟨_,_,path,_,t⟩ := hc.forced (by decide +kernel)
    (by decide : Nat.Coprime 1 4) (by decide)
  obtain ⟨rfl,rfl⟩ := path.trivial hc (by decide)
  exact t

theorem select (t : Piece P Q T R (3*B) 40) (hi : i ≤ 3) :
    Value (center z P) (center z Q) 33 40 i (entry R i (3*B-1)) := by
  have ht := t.border_of_degree (by decide) (h.monic.pow 3)
    (by rw [natDegree_pow,h.degree]) (one_ne_zero (α := K)) (by simpa using h.first)
  refine t.select (by rw [ht,order_pow h.monic.ne_zero,s.root]) (by decide)
    (by have := s.size; omega) (by omega) h.source ?_
  intro w hw _
  rw [ht,order_pow h.monic.ne_zero]
  have := s.simple _ hw
  refine ⟨by omega,?_⟩
  exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg _)) (by decide)

theorem early (t : Piece P Q T R (3*B) 40) (hi : i < 3) : entry R i (3*B-1) = 0 := by
  have a := small h s
  exact (select h s t hi.le).early (by decide) a.ap a.bp a.first a.second (by omega) (by decide)

theorem third (t : Piece P Q T R (3*B) 40) : entry R 3 (3*B-1) ≠ 0 := by
  have a := small h s
  obtain ⟨g,hg,hn⟩ := order_factor h.monic.ne_zero z
  rw [s.root] at hg
  have e := a.endForm (h.chart s.root (by decide)) Shifts.refl h.first h.second
    (h.centered z) hg (d := 1) rfl (by decide) rfl
  exact Eleven.value_nonzero (select h s t le_rfl) (by decide) a.first a.second
    (by simpa using e) hn (mul_ne_zero (by norm_num) h.jn)

theorem ramified (hv : 0 < v) (t : AtIndex (ramify v P) (ramify v Q) (3*B) (v*40) (v*3) w) :
    w ≠ 0 := by
  obtain ⟨_,_,hw,_,rfl⟩ := t.unramify hv (by have := s.size; omega) (by decide)
    (by rw [h.first]; exact h.monic.pow _) (by rw [h.first,natDegree_pow,h.degree])
  exact third h s hw

end J2.ElevenLink
