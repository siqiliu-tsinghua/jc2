module

public import J2.ThreeFives.Corner
public import J2.Local.DeflateX
public import J2.TwoRoots.Eval

/-! # The first polynomial chart after descending the threefold cover -/

@[expose] public section
noncomputable section
namespace J2.ThreeFives
open MvPolynomial TwoRoots Residue

variable {K : Type*} [Field K] {P Q T U V : Plane K} {E F e r s i j : ℕ} {z t L d J : K}

def old (E : ℕ) (P : Plane K) := deflateX 3 (reindex (dir 1 (-1)) E 1 P)

def middle (E : ℕ) (P : Plane K) := reindex (mixed 1 1) E 0 (old E P)
def axisForm (E : ℕ) (P : Plane K) := reindex (mixed 1 1) E 1 (old E P)
def chart (E : ℕ) (d : K) (P : Plane K) :=
  reindex (inward 1 1) (-(E:ℤ)) 1 (center d (middle E P))

theorem stretch (g : Grid P 1 3 E) :
    inflateX 3 (old E P) = reindex (dir 1 (-1)) E 1 P := by
  apply inflateX_deflateX
  intro m hm
  obtain ⟨v,hv,rfl⟩ := reindex_hit hm
  have := g _ hv
  rw [idx_left,wt_dir]
  omega

theorem inflated_hit {m : Exponent} {w : Weight} {a : ℤ} (hp : Bound w P a)
    (ht : inflateX 3 T = reindex w a 1 P) (hm : m ∈ T.support) :
    ∃ v ∈ P.support, a-wt w v = 3*m 0 ∧ v 1 = m 1 := by
  have hh := inflateX_mem (by decide : 0 < 3) hm
  rw [ht] at hh
  obtain ⟨v,hv,h⟩ := reindex_hit hh
  obtain ⟨h₁,h₂⟩ := idx_eq_iff.mp h
  have := hp _ hv
  exact ⟨v,hv,by omega,h₂.symm⟩

namespace Side
variable (h : Side P E L d)
include h

theorem old_hit {m : Exponent} (hm : m ∈ (old E P).support) :
    ∃ v ∈ P.support, (E:ℤ)-v 0+v 1 = 3*m 0 ∧ v 1 = m 1 := by
  obtain ⟨v,hv,he,hy⟩ := inflated_hit h.first (stretch h.grid) hm
  rw [wt_dir] at he
  exact ⟨v,hv,by omega,hy⟩

theorem mixed_bound : Bound (mixed 1 1) (old E P) E := by
  intro m hm
  obtain ⟨v,hv,he,hy⟩ := h.old_hit hm
  have hh := h.high _ hv
  rw [wt_dir,dir_one] at hh
  rw [wt_mixed]
  omega

theorem old_at {M : Type*} [Field M] (f : K →+* M) {a : M} (ha : a ≠ 0) (b : M) :
    atPair f (a^3) b (old E P) = a^E * atPair f a⁻¹ (a*b) P := by
  have hh := congrArg (atPair f a b) (stretch h.grid)
  rw [inflateX,at_subst,map_pow,at_x,at_y,at_reindex h.first f ha,dir_zero,dir_one,
    zpow_neg_one,neg_neg,zpow_one,zpow_natCast] at hh
  exact hh

theorem axis_stretch : inflateX 3 (axisForm E P) = reindex (dir 1 2) (↑(2*E:ℕ)*2) 1 P := by
  rw [P.as_sum,axisForm,old,map_sum,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hg := h.grid _ hm
  have hh := h.first _ hm
  have hl := h.high _ hm
  rw [wt_dir] at hh
  rw [wt_dir,dir_one] at hl
  rw [reindex_monomial,deflateX_monomial,reindex_monomial,inflateX_monomial,reindex_monomial]
  simp only [idx_left,idx_right,wt_mixed,wt_dir]
  congr 2
  rw [idx_eq_iff]
  have hd : 3 ∣ ((E:ℤ)-((m 0:ℤ)*1+m 1*(-1))).toNat := by omega
  have := Nat.mul_div_cancel' hd
  omega

theorem axis_shift (a : K) : inflateX 3 (center a (axisForm E P)) =
    reindex (dir 1 2) (↑(2*E:ℕ)*2) 1 (move a P) := by
  rw [move,reindex_shear (by decide),← h.axis_stretch]
  simp [center,inflateX,subst_subst]

theorem axis_hit {a : K} {m : Exponent} (hm : m ∈ (center a (axisForm E P)).support) :
    ∃ v ∈ (move a P).support, 4*(E:ℤ)-v 0-2*v 1 = 3*m 0 ∧ v 1 = m 1 := by
  have hb : Bound (dir 1 2) (move a P) (↑(2*E:ℕ)*2) :=
    h.high.subst (bound_x _ _) (bound_shiftY (by decide) a)
  obtain ⟨v,hv,he,hy⟩ := inflated_hit hb (h.axis_shift a) hm
  rw [wt_dir] at he
  exact ⟨v,hv,by omega,hy⟩

theorem axis_second (hn : d ≠ 0) :
    Bound (inward 1 1) (center d (axisForm E P)) (-(E:ℤ)) := by
  intro m hm
  obtain ⟨v,hv,he,hy⟩ := h.axis_hit hm
  have hh := (h.other.resolve_left (fun k => hn k.1)).2 _ hv
  rw [wt_dir] at hh
  rw [wt_inward]
  omega

theorem axis_low : Bound (dir 1 (-2)) (center (-L) (axisForm E P)) E := by
  intro m hm
  obtain ⟨v,hv,he,hy⟩ := h.axis_hit hm
  have hh := h.low _ hv
  rw [wt_inward] at hh
  rw [wt_dir]
  omega

end Side

theorem Frame.old_jac [CharZero K] (h : Frame P Q r s L d z t J) (hrs : r+s = 7) :
    jac (old (r*8) P) (old (s*8) Q) = C (J/3)*x K := by
  simpa using jac_inflateX (n := 3) (i := 1) (P := old (r*8) P) (Q := old (s*8) Q)
    (J := J) (by decide) (by
      rw [stretch h.left.grid,stretch h.right.grid]
      exact reverse_source h.left.first h.right.first h.equation (by omega))

end J2.ThreeFives
