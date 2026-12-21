module

public import J2.TwentyFour396.Far
public import J2.Cluster.Focus

/-! # Coordinates T = y and u = T³/x on the two centred polynomials -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open MvPolynomial Cluster Residue Poles

variable {K : Type*} [Field K] {P Q H : Plane K} {r : ℕ} {f L : Polynomial K} {β J : K}

structure Span (P : Plane K) (r : ℕ) : Prop where
  cap : Bound (dir 1 0) P (9*(r:ℤ))
  low : Bound (inward 1 3) P (-(24*(r:ℤ)))

def reciprocal (r : ℕ) (P : Plane K) := reindex (dir 1 0) (9*(r:ℤ)) 1 P

def raw (r : ℕ) (P : Plane K) :=
  reindex (dir 3 (-1)) (3*(r:ℤ)) 0 (reciprocal r P)

def adjust (a h D : K) : Plane K :=
  C a*(y K+1-C h*x K-C D*x K^2)

def panel (a h D μ : K) (r : ℕ) (P : Plane K) :=
  C μ*subst (x K) (adjust a h D) (raw r P)

theorem center_slide (a b : K) (P : Plane K) :
    center a (slide b P) = slide b (center a P) := by
  rw [center,slide,subst_subst,subst_subst]
  simp only [shiftY,pow_one,map_add,map_mul,subst_x,subst_y,subst_C]
  rw [add_right_comm]

theorem Span.bound (g : Span P r) :
    Bound (dir 3 (-1)) (reciprocal r P) (3*(r:ℤ)) := by
  intro d hd
  obtain ⟨v,hv,rfl⟩ := reindex_hit hd
  have ht := g.low _ hv
  rw [wt_inward] at ht
  rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (g.cap _ hv)),wt_dir]
  omega

/-- The change of coordinates agrees with the threefold cover before normalization. -/
theorem Span.cover (g : Span P r) :
    subst (x K*y K) (y K^3) (raw r P) = y K^(3*r)*focus 1 3 (24*r) P := by
  rw [raw,reciprocal,focus,P.as_sum,map_sum,map_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have ht := g.low _ hd
  have hc := g.cap _ hd
  rw [wt_inward] at ht
  rw [wt_dir] at hc
  rw [reindex_monomial,reindex_term,wt_dir,idx_left,idx_right,wt_dir,
    Int.toNat_of_nonneg (show 0 ≤ 9*(r:ℤ)-(↑(d 0)*1+↑(d 1)*0) by omega),
    reindex_term,wt_inward,map_mul,subst_C,map_mul,map_pow,map_pow,subst_x,subst_y,mul_pow,
    ← pow_mul,mul_assoc (x K^_),← pow_add]
  have he : 0 ≤ (3*(r:ℤ)-((9*r-(↑(d 0)*1+↑(d 1)*0))*3+↑(d 1)*(-1))) := by omega
  rw [show (3*(r:ℤ)-((9*r-(↑(d 0)*1+↑(d 1)*0))*3+↑(d 1)*(-1))).toNat =
    (-((↑(1:ℕ):ℤ)*↑(24*r:ℕ))- -((↑(3:ℕ):ℤ)*↑(d 0)+↑(1:ℕ)*↑(d 1))).toNat by omega]
  rw [mul_left_comm (y K^_) (C _),mul_left_comm (y K^_) (x K^_),← pow_add]
  congr 3
  omega

theorem slide_low (h : Bound (inward 1 3) P (-(24*(r:ℤ)))) (b : K) :
    Bound (inward 1 3) (slide b P) (-(24*(r:ℤ))) :=
  h.subst (bound_x K _) (bound_shiftY (by decide) _)

theorem slide_focus (h : Bound (inward 1 3) P (-(24*(r:ℤ)))) (b : K) :
    focus 1 3 (24*r) (slide b P) =
      subst (x K) (shiftY 2 b) (focus 1 3 (24*r) P) := by
  have hx : reindex (inward 1 3) (inward 1 3 0) 1 (x K) = 1 := by
    rw [show x K = monomial (idx 1 0) 1 by simp [monomial_pair],reindex_term]
    simp [wt_idx]
  have hy : reindex (inward 1 3) (inward 1 3 1) 1 (shiftY 1 b) = shiftY 2 b := by
    rw [shiftY,pow_one,map_add,reindex_C_mul,show y K = monomial (idx 0 1) 1 by simp [monomial_pair],
      show x K = monomial (idx 1 0) 1 by simp [monomial_pair],reindex_term,reindex_term,shiftY]
    simp [wt_idx]
  have he := h.reindex_subst (bound_x K _) (bound_shiftY (n := 1) (by decide) b) hx
  rw [hy] at he
  simpa [focus,slide] using he

variable [CharZero K] [IsAlgClosed K]

theorem Stage.spans (h : Stage P Q H f L J β) (hp : Box P 3) (hq : Box Q 4) :
    ∃ b : K, Span (center β (slide b P)) 3 ∧ Span (center β (slide b Q)) 4 ∧
      Far (center β (slide b P)) := by
  obtain ⟨b,hu,hv,hf⟩ := h.far hp hq
  refine ⟨b,⟨hu,?_⟩,⟨hv,?_⟩,hf⟩
  · rw [center_slide]; exact slide_low (r := 3) h.tie.first b
  · rw [center_slide]; exact slide_low (r := 4) h.tie.second b

end J2.TwentyFour396
