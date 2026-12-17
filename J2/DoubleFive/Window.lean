module

public import J2.DoubleFive.Source
public import J2.Octic.Border
public import J2.TwoSeven.Corner

/-! # A common quadratic translation at the heavy root -/

@[expose] public section
noncomputable section
namespace J2.DoubleFive
open MvPolynomial Residue Sixfold.Last OneForty

variable {K : Type*} [Field K] {P Q U V : Plane K} {a b d j z : K} {e : ℕ}

structure Window (P : Plane K) (e : ℕ) (z a b d : K) : Prop where
  high : Bound (dir 1 2) P (↑(4*e:ℕ))
  light : Bound (inward 15 4) (subst (x K) (shiftY 3 d) P) (-(↑(15*e:ℕ):ℤ))
  heavy : Bound (inward 3 1) (near z a b P) (-(↑(3*e:ℕ):ℤ))

def Source (P Q : Plane K) (j : K) : Prop :=
  ∃ W : Plane K, localJac 20 24 P Q = x K^30*(C j*y K^2 + x K^3*W)

structure ChartPair (P Q : Plane K) (a b d j : K) : Prop where
  left : Window P 5 1 a b d
  right : Window Q 6 1 a b d
  first : entry P 0 10 = 1
  second : entry Q 0 12 = 1
  jn : j ≠ 0
  source : Source P Q j

open TwoTwentyFour.Seventh (start)

theorem degree (h : Shape P e) : (border P).natDegree = e*2 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [border_coeff]
    by_contra hn
    have ht := h.high _ (mem_support_iff.mpr hn)
    rw [wt_dir,idx_left,idx_right] at ht
    omega
  · rw [border_coeff]; exact h.last

theorem near_both (h : Shifts 5 6 3 1 (center z P) (center z Q) U V) :
    ∃ a b, U = near z a b P ∧ V = near z a b Q := by
  induction h with
  | refl => exact ⟨0,0,by simp [near,center],by simp [near,center]⟩
  | @push U V H n t _ he hl _ _ ih =>
    obtain ⟨a,b,rfl,rfl⟩ := ih
    have : n = 1 ∨ n = 2 := by have := he.ap; omega
    rcases this with rfl|rfl
    · refine ⟨a+t,b,?_,?_⟩
      all_goals
        simp only [near,subst_subst,shiftY,map_add,map_mul,map_pow,subst_x,subst_y,subst_C]
        congr 2
        ring
    · refine ⟨a,b+t,?_,?_⟩
      all_goals
        simp only [near,subst_subst,shiftY,map_add,map_mul,map_pow,subst_x,subst_y,subst_C]
        congr 2
        ring

variable [CharZero K] [IsAlgClosed K]

theorem Raw.windows (h : Raw P Q d j) :
    ∃ z a b, z ≠ 0 ∧ Window P 5 z a b d ∧ Window Q 6 z a b d := by
  have hp := start h.left
  have hq := start h.right
  obtain ⟨W,hw⟩ := h.source
  have rel : RowRel 20 24 (border P) (border Q) := by
    have hh := congrArg border hw
    rw [border_localJac] at hh
    unfold RowRel
    rw [mul_comm ((24:ℤ):Polynomial K) (border Q)]
    simp only [map_mul,map_pow,border_x,zero_pow (by decide : 30 ≠ 0),zero_mul] at hh
    linear_combination hh
  have gap : Gaps 1 (border P) := fun _ _ _ _ hi => hi
  have h₀ : (border P).rootMultiplicity 0 = 5 := by rw [row_order_zero]; exact hp.ord
  obtain ⟨z,hz,hz',hu⟩ := gap.order_at_zero hp.ne (by rw [h₀,degree h.left]; decide)
  have he := rel.orders (by decide) hp.ne hq.ne (by rw [degree h.left]; decide) z
  rw [h₀,degree h.left] at hu
  have hf : Perturbed (center z P) (center z Q) 5 6 4 30 := by
    refine ⟨by decide,by decide,by decide,row_center_starts hp.ne (by omega),
      row_center_starts hq.ne (by omega),?_⟩
    change x K^30 ∣ localJac 20 24 (center z P) (center z Q)
    simp only [center,localJac_subst_y,hw,map_mul,map_pow,subst_x]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  obtain ⟨U,V,path,_,h₁,h₂⟩ := hf.reach (by decide : 0 < 3) (by decide : 0 < 1)
    (by decide) (by decide)
  obtain ⟨a,b,rfl,rfl⟩ := near_both path
  exact ⟨z,a,b,hz,⟨h.left.high,h.first,h₁⟩,h.right.high,h.second,h₂⟩

omit [CharZero K] [IsAlgClosed K] in
theorem Window.scale (h : Window P e z a b d) (hz : z ≠ 0) (u : K) :
    Window (dilate 1 z u P) e 1 (a/z) (b/z) (d/z) := by
  have hl : subst (x K) (shiftY 3 (d/z)) (dilate 1 z u P) =
      dilate 1 z u (subst (x K) (shiftY 3 d) P) := by
    simp only [shiftY,dilate,subst_subst,map_mul,map_add,map_pow,subst_x,subst_y,subst_C,
      map_one,one_mul]
    rw [mul_add,← mul_assoc (C z) (C (d/z)),← map_mul,mul_div_cancel₀ _ hz]
  have hh : near 1 (a/z) (b/z) (dilate 1 z u P) = dilate 1 z u (near z a b P) := by
    simp only [near,dilate,subst_subst,map_mul,map_add,map_pow,subst_x,subst_y,subst_C,
      map_one,one_mul]
    rw [mul_add,mul_add,mul_add,mul_one,← mul_assoc (C z) (C (a/z)),← map_mul,
      mul_div_cancel₀ _ hz,← mul_assoc (C z) (C (b/z)),← map_mul,mul_div_cancel₀ _ hz]
  exact ⟨h.high.dilate _ _ _,by rw [hl]; exact h.light.dilate _ _ _,
    by rw [hh]; exact h.heavy.dilate _ _ _⟩

omit [CharZero K] [IsAlgClosed K] in
theorem Source.scale (h : Source P Q j) (u v z : K) :
    Source (dilate 1 z u P) (dilate 1 z v Q) (u*v*z^3*j) := by
  obtain ⟨W,hW⟩ := h
  refine ⟨C (u*v*z)*subst (x K) (C z*y K) W,?_⟩
  rw [localJac_dilate_eq,hW]
  simp only [map_mul,map_one,one_mul,map_add,map_pow,subst_C,subst_x,subst_y]
  ring

theorem Raw.chart (h : Raw P Q d j) :
    ∃ (F G : Plane K) (a b d j : K), ChartPair F G a b d j := by
  obtain ⟨z,a,b,hz,hp,hq⟩ := h.windows
  let u := (z^10*entry P 0 10)⁻¹
  let v := (z^12*entry Q 0 12)⁻¹
  have hu := mul_ne_zero (pow_ne_zero 10 hz) h.left.last
  have hv := mul_ne_zero (pow_ne_zero 12 hz) h.right.last
  refine ⟨_,_,_,_,_,_,hp.scale hz u,hq.scale hz v,?_,?_,
    mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero hu) (inv_ne_zero hv))
      (pow_ne_zero _ hz)) h.jn,Source.scale h.source u v z⟩
  · rw [entry_dilate,one_pow,one_mul,mul_assoc]
    exact inv_mul_cancel₀ hu
  · rw [entry_dilate,one_pow,one_mul,mul_assoc]
    exact inv_mul_cancel₀ hv

end J2.DoubleFive
