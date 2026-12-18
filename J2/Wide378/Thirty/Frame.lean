module

public import J2.TwentyEightEnd.Input
public import J2.Cover.Orbit
public import J2.Poles.Factors
public import J2.Poles.NestedSplit

/-! # The column of order thirty and the opposite bounds -/

@[expose] public section
noncomputable section
namespace J2.Wide378.Thirty
open Polynomial Residue Cover Poles Cluster

variable {K : Type*} [Field K] {P Q H U V T R : Plane K}
    {a b z t w J : K} {f g L : K[X]} {m n e k i j l : ℕ}

structure Frame (P Q : Plane K) (f : K[X]) (a J : K) : Prop
    extends Face 2 3 18 2 36 P Q f J where
  unit : a ≠ 0
  root : f.rootMultiplicity a = 30
  axis : f.rootMultiplicity 0 = 6
  leftHigh : Level (dir 1 1) P 72
  rightHigh : Level (dir 1 1) Q 108
  leftLow : Bound (inward 3 1) P (-36)
  rightLow : Bound (inward 3 1) Q (-54)

open Opposite

private theorem width {p k : ℕ} (hp : Bound (mixed 3 1) P (↑(e*18:ℕ)))
    (he : Bound (reverseDir p k) P (↑(e*18:ℕ)))
    (h : p = 1 ∧ k = 2 ∨ p = 3 ∧ k = 7) (t : K) :
    Level (dir 1 1) (MvPolynomial.C t*reindex (mixed 3 1) (↑(e*18:ℕ)) 1 P) (e*36) := by
  apply Bound.C_mul
  intro d hd
  obtain ⟨v,hv,rfl⟩ := reindex_hit hd
  have h₁ := hp v hv
  have h₂ := he v hv
  rw [wt_dir,dir_one,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr h₁),wt_mixed]
  rw [wt_mixed] at h₁
  rw [reverseDir,wt_dir] at h₂
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at * <;> omega

set_option maxHeartbeats 1000000 in
theorem widths : (marks 90 36 9 1).all (fun l =>
    decide (l.w = 18 ∧ (l.p = 1 ∧ l.k = 2 ∨ l.p = 3 ∧ l.k = 7))) = true := by
  decide +kernel

variable [CharZero K] [IsAlgClosed K]

theorem input (h : Routed P Q H z 2 3 90 36 90 36 3 1 18 2 30 ⟨90,9,[]⟩) :
    ∃ P Q f a J, Frame (K := K) P Q f a J := by
  obtain ⟨F,c,G,p,k,w,e,_,hm⟩ := h.reverse
  have h₀ := List.all_eq_true.mp widths _ hm
  rw [decide_eq_true_eq] at h₀
  change w = 18 ∧ _ at h₀
  obtain ⟨rfl,hw⟩ := h₀
  have g := shift_branch h.toBranch c
  obtain ⟨α,β,J,_,_,hf⟩ := face_coordinates g
  obtain ⟨a,ha,hr,_⟩ := orbit g
  obtain ⟨L,κ,hc,he⟩ := g.positions
  have hs := g.corners hc he
  rw [show (Sieve.Edge.mk 90 36 3 1 18 2 30).corners 2 3 = [(0,[30])] by decide +kernel,
    List.mem_singleton,Prod.mk.injEq] at hs
  have hc' := g.column_positions hc
  have ht := hc'.total
  rw [hf.degree,← hc'.order_zero,← masses_total,hs.2] at ht
  have hz : (GD.unitLeading (col H)).rootMultiplicity 0 = 6 := by simp at ht; omega
  exact ⟨_,_,_,a,J,hf,ha,hr _ rfl,hz,width g.leading_left.bound e.first.bound hw α,
    width g.leading_right.bound e.second.bound hw β,original_bound g.leading_left.bound α,
    original_bound g.leading_right.bound β⟩

end J2.Wide378.Thirty
