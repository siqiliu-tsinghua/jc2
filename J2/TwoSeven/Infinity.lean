module

public import J2.TwoSeven.Horizontal
public import J2.Residue.Common
public import J2.Transfer.Regular
public import J2.Coefficients.Translation

/-! # A simultaneous regular chart at infinity -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial Light Residue

variable {K : Type*} [Field K] {P Q T H : Plane K} {t z : K} {k l n : ℕ}

theorem Light.Deep.starts (h : Deep l (l*k) P) (hl : 0 < l)
    (he : (slice P k).eval 0 ≠ 0) : Starts P k := by
  rw [slice_border] at he
  have hn : border P ≠ 0 := fun hh => he (by rw [hh,Polynomial.coeff_zero])
  refine ⟨hn,(Polynomial.natTrailingDegree_le_of_ne_zero he).antisymm ?_⟩
  by_contra! hh
  exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hn (h.coeff (Nat.mul_lt_mul_of_pos_left hh hl))

def atInfinity (n : ℕ) (P : Plane K) := reindex (dir 1 1) n 1 P

theorem total_bound (h : P.totalDegree = n) : Bound (dir 1 1) P n := by
  intro d hd
  have hh := degree_mem hd
  rw [degree_pair,h] at hh
  rw [wt_dir,mul_one,mul_one]; omega

namespace TwoSeven

theorem regular [CharZero K] [IsAlgClosed K]
    (g : Both P Q T t) (h : Branch P Q H z 64 2 3 28 8 4 1 4 3 7) :
    ∃ p : Polynomial K, Deep 8 128 (translateY p (atInfinity 128 P)) ∧
      Deep 8 192 (translateY p (atInfinity 192 Q)) := by
  have hp : Top (axis 1) P 16 := g.h.minimal.horizontal g.h.left
  have hq : Top (axis 1) Q 24 := g.h.minimal.horizontal_right g.h.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (by decide) hq.bound
  obtain ⟨hs,hd,_⟩ := g.top
  have ha := pow_ne_zero n hs
  obtain ⟨hw,he⟩ := g.poles h hr ha
  have hb : Bound (dir 1 1) P (↑(128:ℕ)) := total_bound h.degrees.left
  have hb' : Bound (dir 1 1) Q (↑(192:ℕ)) := total_bound h.degrees.right
  obtain ⟨p,hp'⟩ := (hr.infinity_common hp.bound (by decide) ha hs hw g.h.minimal.keller
    hb (by rw [hd]) (by decide : 0 < 7) rfl he).deep
  refine ⟨p,hp',?_⟩
  have hv : Starts (translateY p (atInfinity 128 P)) 16 := by
    apply hp'.starts (by decide)
    change (slice (translateY p (atInfinity 128 P)) 16).eval 0 ≠ 0
    rw [atInfinity,(reindex_y (w := dir 1 1) (↑(128:ℕ)) hp.bound).translateY_top]
    exact hb.dir_top (i := 112) (by decide) (by decide)
      (by rw [← hd,Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hs)
  obtain ⟨J,hJ,hj⟩ := h.minimal.keller
  have hh : localJac 128 192 (atInfinity 128 P) (atInfinity 192 Q) = C J*x K^318 := by
    have hw : mixed 1 (-1) = dir 1 1 := by funext i; fin_cases i <;> rfl
    have h₀ : Bound (mixed 1 (-1)) P 128 := hw.symm ▸ hb
    have h₁ : Bound (mixed 1 (-1)) Q 192 := hw.symm ▸ hb'
    have ht := column_source h₀ h₁ hj
    rw [Int.cast_neg,Int.cast_one,neg_neg,one_mul,hw] at ht
    exact ht
  have hu : localJac 128 192 (translateY p (atInfinity 128 P)) (translateY p (atInfinity 192 Q)) =
      C J*x K^318 := by
    rw [translateY,localJac_subst_y,hh]
    simp [along_dy,y]
  exact Arc.counterpart_at hv (by decide) (by decide) (by decide) hu (by decide) hJ hp'

end TwoSeven
end J2
