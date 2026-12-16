module

public import J2.QuarticEleven.Source

/-! # The mixed coefficient and normalization of the three leading entries -/

@[expose] public section
noncomputable section
namespace J2.QuarticEleven
open MvPolynomial OneNinetySix Residue

variable {K : Type*} [Field K] {P Q : Plane K} {u a b t c d J D E : K}

theorem lower {i j e : ℕ} (hb : Bound (inward 1 3) P (-(e:ℤ)))
    (h : entry P i j ≠ 0) : e ≤ 3*i+j := by
  have hv := hb _ (mem_support_iff.mpr h)
  rw [wt_inward,idx_left,idx_right] at hv
  omega

theorem Actual.first (g : Actual P Q c d t D E J) : entry P 1 1 ≠ 0 := by
  intro hz
  have hn : entry (localJac 4 11 P Q) 4 2 ≠ 0 := by
    rw [g.source,mul_assoc,entry_scale,← show 0+4 = 4 from rfl,entry_pad,
      entry,← border_coeff]
    simpa [drift] using g.jn
  apply hn
  rw [localJac,entry_sub,entry_mul,entry_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro i hi
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_range] at hi hj
  simp only [Check.entry_radial,entry_dy]
  have ha (l r : ℕ) (hl : l ≤ 3) (hr : l+r = 3) :
      entry P i l = 0 ∨ entry Q (4-i) r = 0 := by
    by_contra! h
    have := lower (e := 4) g.lp h.1
    have := lower (e := 11) g.lq h.2
    exact h.1 (by rw [show i = 1 by omega,show l = 1 by omega,hz])
  rcases ha j (2-j+1) (by omega) (by omega) with ha₁|ha₁ <;>
    rcases ha (j+1) (2-j) (by omega) (by omega) with ha₂|ha₂ <;> simp [ha₁,ha₂]

structure Setup (P Q : Plane K) (c d t D E J : K) : Prop extends Actual P Q c d t D E J where
  p : entry P 0 4 = 1
  q : entry Q 0 11 = 1
  small : entry P 1 1 = 1

theorem Actual.scale (g : Actual P Q c d t D E J) (hu : u ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    Actual (dilate u 1 a P) (dilate u 1 b Q) (c*u^3) (d*u^2) (t*u^4)
      (D*u^8) (E*u^9) (a*b*J*u^4) := by
  refine ⟨⟨by simpa using g.left.scale u one_ne_zero ha,
    by simpa using g.right.scale u one_ne_zero hb,
    g.lp.dilate _ _ _,g.lq.dilate _ _ _,?_⟩,
    mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) g.jn) (pow_ne_zero _ hu),
    mul_ne_zero g.en (pow_ne_zero _ hu)⟩
  rw [localJac_dilate_eq,g.source]
  simp only [drift,map_add,map_sub,map_mul,map_pow,subst_x,subst_y,subst_C,map_one]
  ring

theorem Actual.normalize (g : Actual P Q c d t D E J) :
    ∃ (F G : Plane K) (c d t D E J : K), Setup F G c d t D E J := by
  have hp := g.left.lead
  have hq := g.right.lead
  have hs := g.first
  have hu := div_ne_zero hp hs
  refine ⟨_,_,_,_,_,_,_,_,g.scale hu (inv_ne_zero hp) (inv_ne_zero hq),?_,?_,?_⟩
  all_goals simp [entry_dilate,hp,hq,hs,div_eq_mul_inv]

end J2.QuarticEleven
