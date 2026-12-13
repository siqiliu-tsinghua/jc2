module

public import J2.TwoTen.Ten.Form

/-! # Two independent changes of scale on the rectangular pair -/

@[expose] public section
noncomputable section
namespace J2.TwoTen.Ten
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {s : ℕ} {t u e δ z a m c J : K}

theorem shear_dilation (P : Plane K) (a b d t : K) (hu : u ≠ 0) (i j : ℕ) :
    subst (x K) (y K-C (a*t^i/u)*x K^i-C (b*t^j/u)*x K^j) (dilate t u d P) =
      dilate t u d (subst (x K) (y K-C a*x K^i-C b*x K^j) P) := by
  simp only [dilate,map_mul,map_sub,map_pow,subst_subst,subst_x,subst_y,subst_C]
  congr 3
  rw [mul_sub,mul_sub,← mul_assoc,← map_mul,mul_div_cancel₀ _ hu,
    ← mul_assoc,← map_mul,mul_div_cancel₀ _ hu]
  simp only [map_mul,map_pow]
  ring

theorem Form.scale (h : Form s e δ a m P) (ht : t ≠ 0) (hu : u ≠ 0) (b : K) :
    Form s (e*t) (δ*t/u) (a*t^2/u) (m*t/u) (dilate t u b P) := by
  refine ⟨h.width.dilate _ _ _,h.height.dilate _ _ _,?_,?_⟩
  · have he := shear_dilation P m a b t hu 1 2
    simp only [pow_one] at he
    rw [trim,he]
    exact h.low.dilate _ _ _
  · have he := shear_dilation (turnW s P) e δ (b*t^s*u^(2*s)) u⁻¹ (inv_ne_zero ht) 0 1
    simp only [pow_zero,pow_one,mul_one,div_inv_eq_mul,← div_eq_mul_inv,div_mul_eq_mul_div] at he
    rw [slide,h.rect.turn_scale ht hu,he]
    exact h.high.dilate _ _ _

theorem path_scale (t : K) (hu : u ≠ 0) :
    subst (C t*x K) (C u*y K) (path c a m) =
      C u * path (c*t^3/u) (a*t^2/u) (m*t/u) := by
  simp only [path,map_mul,map_add,map_pow,subst_y,subst_x,subst_C]
  conv_rhs =>
    rw [mul_add,mul_add,mul_add,← mul_assoc,← map_mul,mul_div_cancel₀ _ hu,
      ← mul_assoc,← map_mul,mul_div_cancel₀ _ hu,← mul_assoc,← map_mul,mul_div_cancel₀ _ hu]
  simp only [map_mul,map_pow]
  ring

theorem Pair.scale (h : Pair P Q J e δ c a m) (ht : t ≠ 0) (hu : u ≠ 0) (b d : K) :
    Pair (dilate t u b P) (dilate t u d Q) (b*d*u^3*J) (e*t) (δ*t/u)
      (c*t^3/u) (a*t^2/u) (m*t/u) := by
  refine ⟨h.left.scale ht hu _,h.right.scale ht hu _,?_⟩
  rw [localJac_dilate_eq,h.eqn]
  simp only [target,map_mul,map_add,map_pow,map_one,subst_C,subst_x,path_scale _ hu]
  have he : C u*C (δ*t/u) = (C δ*C t : Plane K) := by
    rw [← map_mul,mul_div_cancel₀ _ hu,map_mul]
  linear_combination - C b*C d*C J*C u^2*C e^2*C t^2*x K^3*
    path (c*t^3/u) (a*t^2/u) (m*t/u) * he

structure Monic (P Q : Plane K) (J e δ c a m : K) : Prop extends Pair P Q J e δ c a m where
  p : entry P 0 6 = 1
  q : entry Q 0 10 = 1

theorem monic [CharZero K] [IsAlgClosed K] {R : Plane K}
    (g : Input P Q R z J) (hz : z ≠ 0) :
    ∃ (U V : Plane K) (κ δ c a m : K), Monic U V κ 1 δ c a m ∧ κ ≠ 0 := by
  obtain ⟨U,V,δ,κ,a,m,hp,hq,hκ,hj⟩ := sheets g hz
  have ht : Pair (back 3 U) (back 5 V) κ 1 δ (-z)⁻¹ a m :=
    ⟨hp.form,hq.form,back_source hp.width hq.width hj⟩
  have hh := ht.scale one_ne_zero one_ne_zero ((z^2)^3)⁻¹ ((z^2)^5)⁻¹
  simp only [one_pow,div_one,mul_one] at hh
  refine ⟨_,_,_,_,_,_,_,⟨hh,?_,?_⟩,by simp [hz,hκ]⟩
  · rw [entry_dilate,hp.lead]
    simp [inv_mul_cancel₀ (pow_ne_zero 3 (pow_ne_zero 2 hz))]
  · rw [entry_dilate,hq.lead]
    simp [inv_mul_cancel₀ (pow_ne_zero 5 (pow_ne_zero 2 hz))]

theorem Monic.scale (h : Monic P Q J e δ c a m) (ht : t ≠ 0) (hu : u ≠ 0) :
    Monic (dilate t u⁻¹ (u^6) P) (dilate t u⁻¹ (u^10) Q) (u^13*J) (e*t) (δ*t*u)
      (c*t^3*u) (a*t^2*u) (m*t*u) := by
  have hg := h.toPair.scale ht (inv_ne_zero hu) (u^6) (u^10)
  rw [show u^6*u^10*u⁻¹^3 = u^13 by field_simp] at hg
  simp only [div_inv_eq_mul] at hg
  refine ⟨hg,?_,?_⟩
  · rw [entry_dilate,h.p,pow_zero,one_mul,mul_one,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ hu)]
  · rw [entry_dilate,h.q,pow_zero,one_mul,mul_one,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ hu)]

theorem Monic.change (h : Monic P Q J e δ c a m) (hu : u ≠ 0) :
    Monic (dilate 1 u⁻¹ (u^6) P) (dilate 1 u⁻¹ (u^10) Q) (u^13*J) e (δ*u)
      (c*u) (a*u) (m*u) := by simpa using h.scale one_ne_zero hu

theorem Monic.weighted (h : Monic P Q J e δ c a m) (ht : t ≠ 0) :
    Monic (dilate t 1 1 P) (dilate t 1 1 Q) J (e*t) (δ*t) (c*t^3) (a*t^2) (m*t) := by
  simpa using h.scale ht one_ne_zero

end J2.TwoTen.Ten
