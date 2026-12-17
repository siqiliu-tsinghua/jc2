module

public import J2.TripleSeven.Shape
public import J2.OneNinetySix.Scale

/-! # Monic normalization and the remaining change of scale -/

@[expose] public section
noncomputable section
namespace J2.TripleSeven
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {a v t b c d J D E : K} {e r s : ℕ}

theorem Shape.scale (g : Shape P e d) (u : K) (hv : v ≠ 0) (ha : a ≠ 0) :
    Shape (dilate u v a P) e (d*u^3/v) := by
  refine ⟨g.degree.dilate _ _ _,?_,?_,by simp [entry_dilate,ha,hv,g.lead]⟩
  · intro i hi
    apply g.parity
    rw [mem_support_iff,← idx_eta i,← entry,entry_dilate] at hi
    exact mem_support_iff.mpr (by simpa [entry] using (right_ne_zero_of_mul hi))
  have he : subst (x K) (trim (d*u^3/v)) (dilate u v a P) =
      dilate u v a (subst (x K) (trim d) P) := by
    simp only [dilate,subst_subst,map_mul,map_sub,map_pow,subst_x,subst_y,subst_C,trim]
    congr 3
    rw [mul_sub,← mul_assoc,← map_mul,mul_div_cancel₀ _ hv]
    simp only [map_mul,map_pow]
    ring
  rw [he]
  exact g.reg.dilate _ _ _

theorem Table.scale (g : Table r s P Q c d t D E J) (u : K) (hv : v ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    Table r s (dilate u v a P) (dilate u v b Q) (c*u^5/v) (d*u^3/v) (t*u^7/v)
      (D*u^14/v^2) (E*u^16/v^2) (a*b*v^3*J) := by
  refine ⟨g.left.scale u hv ha,g.right.scale u hv hb,?_⟩
  have hd : subst (C u*x K) (C v*y K) (motion t c d) =
      C v*motion (t*u^7/v) (c*u^5/v) (d*u^3/v) := by
    simp only [motion,map_add,map_sub,map_mul,map_pow,subst_x,subst_y,subst_C]
    rw [mul_add,mul_add,mul_sub,← mul_assoc,← map_mul,mul_div_cancel₀ _ hv,
      ← mul_assoc,← map_mul,mul_div_cancel₀ _ hv,← mul_assoc,← map_mul,mul_div_cancel₀ _ hv]
    simp only [map_mul,map_pow]
    ring
  rw [localJac_dilate_eq,g.source]
  simp only [map_mul,map_add,map_pow,subst_C,subst_x,hd]
  have hD : C v^2*C (D*u^14/v^2) = (C D*C u^14 : Plane K) := by
    rw [← map_pow,← map_mul,mul_div_cancel₀ _ (pow_ne_zero 2 hv),map_mul,map_pow]
  have hE : C v^2*C (E*u^16/v^2) = (C E*C u^16 : Plane K) := by
    rw [← map_pow,← map_mul,mul_div_cancel₀ _ (pow_ne_zero 2 hv),map_mul,map_pow]
  linear_combination -C a*C b*C v*C J*x K^14*hD - C a*C b*C v*C J*x K^16*hE

structure MonicPair (r s : ℕ) (P Q : Plane K) (c d t D E J : K) : Prop extends Actual r s P Q c d t D E J where
  p : entry P 0 r = 1
  q : entry Q 0 s = 1

theorem Actual.monic (g : Actual r s P Q c d t D E J) :
    ∃ (U V : Plane K) (j : K), MonicPair r s U V c d t D E j := by
  have ha := inv_ne_zero g.left.lead
  have hb := inv_ne_zero g.right.lead
  have ht := g.toTable.scale 1 one_ne_zero ha hb
  simp only [one_pow,mul_one,div_one] at ht
  refine ⟨_,_,_,⟨ht,g.ratio,mul_ne_zero (mul_ne_zero ha hb) g.jn,g.en⟩,?_,?_⟩
  · simp [entry_dilate,g.left.lead]
  · simp [entry_dilate,g.right.lead]

theorem MonicPair.scale (g : MonicPair r s P Q c d t D E J) (hv : v ≠ 0) :
    ∃ (u w l F G j : K), MonicPair r s (dilate 1 v (v^r)⁻¹ P) (dilate 1 v (v^s)⁻¹ Q) u w l F G j := by
  have ha := inv_ne_zero (pow_ne_zero r hv)
  have hb := inv_ne_zero (pow_ne_zero s hv)
  have ht := g.toTable.scale 1 hv ha hb
  simp only [one_pow,mul_one] at ht
  refine ⟨_,_,_,_,_,_,⟨ht,g.ratio,?_,?_⟩,?_,?_⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) (pow_ne_zero _ hv)) g.jn
  · exact div_ne_zero g.en (pow_ne_zero _ hv)
  · simp [entry_dilate,g.p,hv]
  · simp [entry_dilate,g.q,hv]

theorem scaled_value (hv : v ≠ 0) {n : ℕ} (he : n ≤ e) (hp : entry P 0 (e-n) = v^n) :
    entry (dilate 1 v (v^e)⁻¹ P) 0 (e-n) = 1 := by
  rw [entry_dilate,hp,one_pow,one_mul,mul_assoc,← pow_add,Nat.sub_add_cancel he,
    inv_mul_cancel₀ (pow_ne_zero _ hv)]

end J2.TripleSeven
