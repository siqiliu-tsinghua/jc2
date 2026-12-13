module

public import J2.Local.Tree

/-! # Covering the crossing edges by finite lists -/

@[expose] public section
namespace J2

namespace Sieve

structure Edge where
  M : ℕ
  B : ℕ
  u : ℕ
  v : ℕ
  D : ℕ
  c : ℕ
  k : ℕ
  deriving DecidableEq, Repr

def over {α : Type} (n : ℕ) (p : ℕ → List α) : List α :=
  (List.range (n+1)).flatMap p

theorem mem_over {α : Type} {n i : ℕ} {p : ℕ → List α} {y : α}
    (hi : i ≤ n) (h : y ∈ p i) : y ∈ over n p :=
  List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le hi),h⟩

def withSlope (M B u v : ℕ) : List Edge :=
  let D := u*B-v*M
  let c := u-v
  if u ≤ D ∧ 0 < v ∧ D ∣ M-B ∧ c*(M%u) < D ∧ Nat.Coprime u v then
    over (M/u) fun k =>
      if D < c*k then [⟨M,B,u,v,D,c,k⟩] else []
  else []

def withCorner (M B : ℕ) : List Edge :=
  if 3 ≤ B then
    over (M/2) fun u => (List.range u).flatMap (withSlope M B u)
  else []

def edges (g : ℕ) : List Edge :=
  over (g-3) fun M => over (min (M-1) (g-M)) (withCorner M)

end Sieve

open Sieve

variable {g M B u v D c k G : ℕ}

theorem EdgeData.two (h : EdgeData g M B u v D c k) : 2 ≤ k := by
  have hlt : c < D := by have := h.pos; have := h.sum; have := h.lower; have := h.up; omega
  by_contra! hlt'
  have hle := Nat.mul_le_mul_left c (show k ≤ 1 by omega)
  have := h.heavy
  omega

theorem EdgeData.mem (h : EdgeData g M B u v D c k) (hg : g ≤ G) :
    (⟨M,B,u,v,D,c,k⟩ : Edge) ∈ edges G := by
  have := h.limit
  have := h.height
  have := h.above
  refine mem_over (show M ≤ G-3 by omega) (mem_over (show B ≤ min (M-1) (G-M) by omega) ?_)
  unfold withCorner
  rw [ite_eq_left h.height]
  have hu := (Nat.mul_le_mul_left u h.two).trans h.multiple
  refine mem_over ((Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hu) ?_
  refine List.mem_flatMap.mpr ⟨v,List.mem_range.mpr h.slope,?_⟩
  unfold withSlope
  dsimp only
  rw [← h.weight,← h.sum,ite_eq_left ⟨h.lower,h.pos,h.divides,h.first,h.primitive⟩]
  refine mem_over ((Nat.le_div_iff_mul_le h.up).mpr ((Nat.mul_comm k u).trans_le h.multiple)) ?_
  simp [h.heavy]

end J2
