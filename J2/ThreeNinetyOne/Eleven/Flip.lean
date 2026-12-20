module

public import J2.ThreeNinetyOne.Eleven.Windows
public import J2.Residue.PowerEquality
public import J2.Residue.ReadZoom
public import J2.Residue.Two

/-! # Reversing a quadratic centre under the weight (1,2) -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open MvPolynomial Residue

variable {K : Type*} [Field K]
    {P Q R S T : Plane K} {a b c d e s β J u v : K} {m n i j k t : ℕ}

theorem arc_bound (a b c : K) : Bound (dir 1 2) (arc a b c) 2 := by
  have h₀ := bound_shiftY (K := K) (w := dir 1 2) (n := 2) (by decide) a
  have h₁ := h₀.subst (bound_x K _) (bound_shiftY (n := 1) (by decide) b)
  have h₂ := h₁.subst (bound_x K _) (bound_shiftY (n := 0) (by decide) c)
  simp only [shiftY,map_add,map_mul,map_pow,subst_y,subst_C,subst_x,pow_zero,pow_one,mul_one] at h₂
  convert h₂ using 2
  · unfold arc
    ring
  rfl

theorem flip_x (K : Type*) [Field K] (i : ℕ) (r : ℤ) :
    reindex (dir 1 2) r 1 (x K^i) = x K^(r-i).toNat := by
  rw [show x K^i = MvPolynomial.monomial (idx i 0) 1 by rw [monomial_pair]; simp,reindex_term]
  simp [wt_idx]

theorem flip_arc (a b c : K) :
    reindex (dir 1 2) 2 1 (arc a b c) = arc c b a := by
  have hy : reindex (dir 1 2) 2 1 (y K) = y K := by
    conv_lhs => rw [show y K = MvPolynomial.monomial (idx 0 1) 1 by rw [monomial_pair,idx_left,idx_right,pow_zero,pow_one,map_one,one_mul,one_mul],reindex_term]
    rw [wt_idx,idx_right,show (2 - ((↑(0:ℕ):ℤ)*dir 1 2 0+↑(1:ℕ)*dir 1 2 1)).toNat = 0 by decide,pow_zero,pow_one,map_one,one_mul,one_mul]
  rw [arc,map_add,map_add,map_add,reindex_C_mul,flip_x,reindex_C_mul,
    ← pow_one (x K),flip_x,reindex_C,hy,arc]
  norm_num
  ring

theorem flip_any {M : ℤ} (hp : Bound (dir 1 2) P M) (a b c : K) :
    reindex (dir 1 2) M 1 (subst (x K) (arc a b c) P) =
      subst (x K) (arc c b a) (reindex (dir 1 2) M 1 P) := by
  rw [P.as_sum,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have h := hp k hk
  rw [wt_dir] at h
  let r : ℤ := M-(k 1:ℤ)*2
  have hx : Bound (dir 1 2) (x K^k 0) r :=
    ((bound_x K _).pow _).mono (by unfold r; rw [dir_zero]; omega)
  have hy := arc_bound a b c
  rw [reindex_term,monomial_pair]
  simp only [map_mul,map_pow,subst_C,subst_x,subst_y]
  rw [reindex_C_mul,show M = r+↑(k 1)*2 by unfold r; ring,
    hx.reindex_mul (hy.pow _) 1,hy.reindex_pow,flip_arc,flip_x,wt_dir]
  rw [show r+↑(k 1)*2-(↑(k 0)*1+↑(k 1)*2) = r-↑(k 0) by ring]

theorem flip_subst (hp : Bound (dir 1 2) P (m*2:ℤ)) (a b c : K) :
    invert 2 m (subst (x K) (arc a b c) P) =
      subst (x K) (arc c b a) (invert 2 m P) :=
  flip_any hp a b c

theorem flip_bound (hp : Bound (dir 1 2) P (m*2:ℤ))
    (hb : Bound (dir 1 (-1)) (subst (x K) (arc a b c) P) (m*2-n:ℤ)) :
    Bound (inward 3 1) (subst (x K) (arc c b a) (invert 2 m P)) (-↑n) := by
  rw [← flip_subst hp]
  intro k hk
  obtain ⟨u,hu,rfl⟩ := reindex_hit hk
  have := hb u hu
  rw [wt_dir] at this
  rw [wt_inward,idx_left,idx_right,wt_dir]
  omega

end J2.ThreeNinetyOne.Eleven
