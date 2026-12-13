module

public import J2.OneNinetySix.Source
public import J2.TwoSeven.Corner

/-! # Dilation of the two coordinates and independent normalization of the outputs -/

@[expose] public section
noncomputable section
namespace J2.OneNinetySix
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {a b c d v t D E J : K} {e : ℕ}

theorem Shape.off (g : Shape P e c d) {i j : ℕ} (hi : e < i+j) : entry P i j = 0 :=
  entry_zero g.degree hi

theorem Shape.bottom (g : Shape P e c d) {j : ℕ} (hj : 4*j < e) : entry P 0 j = 0 := by
  have h₀ : border (subst (x K) (undo c d) P) = border P := by simp [border_subst,undo]
  rw [entry,← border_coeff,← h₀,border_coeff]
  by_contra hn
  have ht := g.reg _ (mem_support_iff.mpr hn)
  rw [wt_inward,idx_left,idx_right] at ht
  omega

theorem Shape.scale (g : Shape P e c d) (u : K) (hv : v ≠ 0) (ha : a ≠ 0) :
    Shape (dilate u v a P) e (c*u^3/v) (d*u^2/v) := by
  refine ⟨g.degree.dilate _ _ _,?_,by simp [entry_dilate,ha,hv,g.lead]⟩
  have he : subst (x K) (undo (c*u^3/v) (d*u^2/v)) (dilate u v a P) =
      dilate u v a (subst (x K) (undo c d) P) := by
    simp only [dilate,subst_subst,map_mul,map_sub,map_pow,subst_x,subst_y,subst_C,undo]
    congr 3
    rw [mul_sub,mul_sub,← mul_assoc,← map_mul,mul_div_cancel₀ _ hv]
    rw [← mul_assoc,← map_mul,mul_div_cancel₀ _ hv]
    simp only [map_mul,map_pow]
    ring
  rw [he]
  exact g.reg.dilate _ _ _

theorem Table.scale (g : Table P Q c d t D E J) (u : K) (hv : v ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    Table (dilate u v a P) (dilate u v b Q) (c*u^3/v) (d*u^2/v) (t*u^4/v)
      (D*u^8/v^2) (E*u^9/v^2) (a*b*v^3*J) := by
  refine ⟨g.left.scale u hv ha,g.right.scale u hv hb,?_⟩
  have hd : subst (C u*x K) (C v*y K) (drift t c d) =
      C v*drift (t*u^4/v) (c*u^3/v) (d*u^2/v) := by
    simp only [drift,map_add,map_sub,map_mul,map_pow,subst_x,subst_y,subst_C]
    rw [mul_add,mul_add,mul_sub,← mul_assoc,← map_mul,mul_div_cancel₀ _ hv,
      ← mul_assoc,← map_mul,mul_div_cancel₀ _ hv,← mul_assoc,← map_mul,mul_div_cancel₀ _ hv]
    simp only [map_mul,map_pow]
    ring
  rw [localJac_dilate_eq,g.source]
  simp only [map_mul,map_add,map_pow,subst_C,subst_x,hd]
  have hD : C v^2*C (D*u^8/v^2) = (C D*C u^8 : Plane K) := by
    rw [← map_pow,← map_mul,mul_div_cancel₀ _ (pow_ne_zero 2 hv),map_mul,map_pow]
  have hE : C v^2*C (E*u^9/v^2) = (C E*C u^9 : Plane K) := by
    rw [← map_pow,← map_mul,mul_div_cancel₀ _ (pow_ne_zero 2 hv),map_mul,map_pow]
  linear_combination -C a*C b*C v*C J*x K^8*hD - C a*C b*C v*C J*x K^9*hE

structure MonicPair (P Q : Plane K) (c d t D E J : K) : Prop extends Actual P Q c d t D E J where
  p : entry P 0 4 = 1
  q : entry Q 0 7 = 1

theorem Actual.monic (g : Actual P Q c d t D E J) :
    ∃ (U V : Plane K) (j : K), MonicPair U V c d t D E j := by
  have ha := inv_ne_zero g.left.lead
  have hb := inv_ne_zero g.right.lead
  have ht := g.toTable.scale 1 one_ne_zero ha hb
  simp only [one_pow,mul_one,div_one] at ht
  refine ⟨_,_,_,⟨ht,mul_ne_zero (mul_ne_zero ha hb) g.jn,g.en⟩,?_,?_⟩
  · simp [entry_dilate,g.left.lead]
  · simp [entry_dilate,g.right.lead]

structure Setup (P Q : Plane K) (c d t D E J : K) : Prop extends MonicPair P Q c d t D E J where
  next : entry P 0 3 = 1

theorem MonicPair.scale (g : MonicPair P Q c d t D E J) (hn : entry P 0 3 ≠ 0) :
    ∃ (U V : Plane K) (c d t D E J : K), Setup U V c d t D E J := by
  have ha := inv_ne_zero (pow_ne_zero 4 hn)
  have hb := inv_ne_zero (pow_ne_zero 7 hn)
  have ht := g.toTable.scale 1 hn ha hb
  simp only [one_pow,mul_one] at ht
  refine ⟨_,_,_,_,_,_,_,_,⟨⟨ht,?_,?_⟩,?_,?_⟩,?_⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) (pow_ne_zero _ hn)) g.jn
  · exact div_ne_zero g.en (pow_ne_zero _ hn)
  · simp [entry_dilate,g.p,hn]
  · simp [entry_dilate,g.q,hn]
  · rw [entry_dilate,one_pow,one_mul,mul_assoc,← pow_succ,inv_mul_cancel₀ (pow_ne_zero _ hn)]

end J2.OneNinetySix
